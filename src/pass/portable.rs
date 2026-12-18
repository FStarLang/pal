//! `--portable` layout: one translation for both pointer widths.
//!
//! Under `--portable` the generated modules make no assumption about the
//! target, so `Pulse.Lib.C.Palow.Target.ptr_64` is abstract and with it the
//! size of a pointer, of `size_t` and of `ptrdiff_t`. Every scalar the model
//! knows has a fixed size apart from those three, so a struct's layout is a
//! function of that one boolean: clang gives the layout for the width it
//! parsed for, and the other one follows from the same C rules.
//!
//! The emitter writes layouts as numerals throughout, which is what keeps its
//! proofs arithmetic on closed terms. Rather than thread a second kind of
//! number through it, it is run twice -- once for each width -- and the two
//! translations are merged: where they differ only in numerals, each such
//! numeral becomes `(if Pulse.Lib.C.Palow.Target.ptr_64 then <64> else <32>)`,
//! and the proofs are then checked against both layouts at once. Where they
//! differ in anything else the module is left as it was for the width clang
//! parsed for, which is what `--portable` produced before: the merge can only
//! make a module hold on more targets, never make one say something new.
//!
//! The other width's layout is computed here, by the ordinary C rules with
//! every scalar aligned to its size -- the same rule `Pulse.Lib.C.Palow`
//! fixes for the scalars it knows (`uint64_t_alignof` is 8 on every target).
//! That is the model's assumption, not this module's: the targets it admits
//! align every scalar naturally (ILP32 on ARM, MIPS, RISC-V or Windows; LP64;
//! LLP64). The i386 System V ABI, which aligns `uint64_t` and `double` in a
//! struct to 4, is not one of them. An enumeration whose values fit an `int` is
//! taken to have its size (no `-fshort-enums`).
//!
//! An aggregate whose layout depends on the width is laid out again only if
//! it is known to follow those rules on every target (`TypeLayout::by_rules`):
//! it is built from pointers, `size_t`, the scalars of one width, plain
//! enumerations, arrays whose length is written in numbers and structs and unions of those, with no attribute of its
//! own. `isLaidOutByRules` in cpp/impl.cpp is the whole list; a type it does
//! not name does not qualify. The rules must besides reproduce clang's layout
//! for the width clang parsed for. Where either fails the whole translation
//! unit keeps its single-width layout, exactly as `--portable` produced it
//! before.
//!
//! The declarations are those the preprocessor left for the target clang
//! parsed for. A struct whose members themselves are chosen with `#if` by the
//! target's width is beyond what can be seen here.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ir::{DeclT, FieldT, LayoutKey, LayoutTable, TranslationUnit, Type, TypeLayout, TypeT};

/// The definitions the layout rules need, by name.
struct Defs<'a> {
    structs: HashMap<&'a str, &'a [crate::ir::Field]>,
    unions: HashMap<&'a str, &'a [crate::ir::Field]>,
    typedefs: HashMap<&'a str, &'a Rc<Type>>,
}

impl<'a> Defs<'a> {
    fn of(tu: &'a TranslationUnit) -> Self {
        let mut d = Defs {
            structs: HashMap::new(),
            unions: HashMap::new(),
            typedefs: HashMap::new(),
        };
        for decl in &tu.decls {
            match &decl.val {
                DeclT::StructDefn(s) => {
                    d.structs.insert(&s.name.val, &s.fields);
                }
                DeclT::UnionDefn(u) => {
                    d.unions.insert(&u.name.val, &u.fields);
                }
                DeclT::Typedef(t) => {
                    d.typedefs.insert(&t.name.val, &t.body);
                }
                _ => {}
            }
        }
        d
    }

    fn fields(&self, key: &LayoutKey) -> Option<&'a [crate::ir::Field]> {
        match key {
            LayoutKey::Struct(n) => self.structs.get(&**n).copied(),
            LayoutKey::Union(n) => self.unions.get(&**n).copied(),
            LayoutKey::Typedef(_) => None,
        }
    }
}

/// Whether the size or alignment of `ty` depends on the pointer width.
fn depends_on_width(defs: &Defs, ty: &Type, seen: &mut HashSet<LayoutKey>) -> bool {
    match &ty.val {
        TypeT::SizeT | TypeT::PtrdiffT | TypeT::Pointer(..) | TypeT::FnPtr { .. } => true,
        TypeT::FixedArray(t, _) | TypeT::FlexArray(t) => depends_on_width(defs, t, seen),
        TypeT::Refine(t, _)
        | TypeT::RefineAlways(t, _)
        | TypeT::RefineUninit(t, _)
        | TypeT::RefineValue(t, ..)
        | TypeT::Plain(t)
        | TypeT::Nullable(t)
        | TypeT::Overread(t) => depends_on_width(defs, t, seen),
        TypeT::TypeRef(k) => key_depends_on_width(defs, &LayoutKey::of_type_ref(k), seen),
        // The translation's integers have the width of the C type on the
        // target clang parsed for; a C type whose width another target may
        // pick differently keeps the aggregate from being laid out again (see
        // `isLaidOutByRules` in cpp/impl.cpp).
        TypeT::Void
        | TypeT::Bool
        | TypeT::Int { .. }
        | TypeT::Float { .. }
        | TypeT::SpecInt
        | TypeT::SpecNat
        | TypeT::SLProp => false,
        // A type the translation could not make sense of (`long double`,
        // `_Atomic`) has no layout of its own here: an aggregate with one
        // that depends on the width otherwise is not laid out again
        // (`Rules::size_align`), and any use of one is a translation error.
        // Counting it as dependent would stop every unit that includes a
        // header with one, such as `max_align_t` in <stddef.h>.
        TypeT::Unknown | TypeT::Error => false,
    }
}

fn key_depends_on_width(defs: &Defs, key: &LayoutKey, seen: &mut HashSet<LayoutKey>) -> bool {
    if !seen.insert(key.clone()) {
        return false;
    }
    if let LayoutKey::Typedef(n) = key {
        return defs
            .typedefs
            .get(&**n)
            .is_some_and(|b| depends_on_width(defs, b, seen));
    }
    defs.fields(key).is_some_and(|fs| {
        fs.iter()
            .any(|f| depends_on_width(defs, &f.val.logical_type(&f.loc), seen))
    })
}

fn align_up(n: u64, a: u64) -> u64 {
    n.div_ceil(a) * a
}

/// The layout C gives the named types at pointer width `w`, by the ordinary
/// rules: each member at the next multiple of its alignment, the aggregate
/// aligned like its strictest member and padded to a multiple of that.
struct Rules<'a, 'b> {
    defs: &'b Defs<'a>,
    clang: &'b LayoutTable,
    w: u64,
    memo: HashMap<LayoutKey, Option<TypeLayout>>,
    /// For each struct laid out, the fields followed by padding.
    padded: HashMap<LayoutKey, HashSet<String>>,
}

impl Rules<'_, '_> {
    /// Whether no object has this size: none is larger than `PTRDIFF_MAX`.
    fn too_large(&self, size: u64) -> bool {
        self.w == 4 && size > i32::MAX as u64
    }

    fn size_align(&mut self, ty: &Type) -> Option<(u64, u64)> {
        match &ty.val {
            TypeT::Bool => Some((1, 1)),
            TypeT::Int { width, .. } if matches!(width, 8 | 16 | 32 | 64) => {
                let n = u64::from(*width / 8);
                Some((n, n))
            }
            TypeT::Float { width } if matches!(width, 32 | 64) => {
                let n = u64::from(*width / 8);
                Some((n, n))
            }
            TypeT::SizeT | TypeT::PtrdiffT | TypeT::Pointer(..) | TypeT::FnPtr { .. } => {
                Some((self.w, self.w))
            }
            TypeT::FixedArray(t, n) => {
                let (s, a) = self.size_align(t)?;
                Some((s.checked_mul(*n)?, a))
            }
            TypeT::Refine(t, _)
            | TypeT::RefineAlways(t, _)
            | TypeT::RefineUninit(t, _)
            | TypeT::RefineValue(t, ..)
            | TypeT::Plain(t)
            | TypeT::Nullable(t)
            | TypeT::Overread(t) => self.size_align(t),
            TypeT::TypeRef(k) => {
                let l = self.layout(&LayoutKey::of_type_ref(k))?;
                Some((l.size, l.align))
            }
            _ => None,
        }
    }

    fn layout(&mut self, key: &LayoutKey) -> Option<TypeLayout> {
        if let Some(l) = self.memo.get(key) {
            return l.clone();
        }
        // A type that contains itself has no size; stop the recursion.
        self.memo.insert(key.clone(), None);
        let l = self.compute(key);
        self.memo.insert(key.clone(), l.clone());
        l
    }

    fn compute(&mut self, key: &LayoutKey) -> Option<TypeLayout> {
        // A type whose layout does not depend on the width is laid out the
        // same at both: clang's layout, whatever made it.
        if !key_depends_on_width(self.defs, key, &mut HashSet::new())
            && let Some(l) = self.clang.get(key)
        {
            return Some(l.clone());
        }
        match (self.clang.get(key), key) {
            (Some(l), _) if l.by_rules => {}
            // A typedef made before the struct it names has no layout in the
            // table. It is what it names: an attribute on it counts against
            // the members that have it for a type.
            (None, LayoutKey::Typedef(_)) => {}
            _ => return None,
        }
        if let LayoutKey::Typedef(n) = key {
            let body = (*self.defs.typedefs.get(&**n)?).clone();
            let (size, align) = self.size_align(&body)?;
            if self.too_large(size) {
                return None;
            }
            return Some(TypeLayout {
                size,
                align,
                ..Default::default()
            });
        }
        let fields = self.defs.fields(key)?;
        let union = matches!(key, LayoutKey::Union(_));
        let (mut end, mut align) = (0u64, 1u64);
        let mut offsets = Vec::new();
        let mut padded = HashSet::new();
        let mut prev: Option<&str> = None;
        for f in fields {
            let FieldT::Plain { name, ty } = &f.val else {
                return None;
            };
            let (s, a) = match &crate::ir::peel_type(ty).val {
                // A flexible array member takes no room, but it is aligned
                // like its element and so is the struct.
                TypeT::FlexArray(el) => (0, self.size_align(el)?.1),
                _ => self.size_align(ty)?,
            };
            align = align.max(a);
            if union {
                end = end.max(s);
            } else {
                let off = align_up(end, a);
                if off > end
                    && let Some(p) = prev
                {
                    padded.insert(p.to_string());
                }
                offsets.push((name.val.clone(), off));
                end = off + s;
                prev = Some(&name.val);
            }
        }
        if align_up(end, align) > end
            && let Some(p) = prev
        {
            padded.insert(p.to_string());
        }
        if self.too_large(align_up(end, align)) {
            return None;
        }
        if !union {
            self.padded.insert(key.clone(), padded);
        }
        Some(TypeLayout {
            size: align_up(end, align),
            align,
            field_offsets: offsets,
            field_bit_offsets: Vec::new(),
            by_rules: true,
        })
    }
}

/// For each struct, by name, the fields that padding follows at one width or
/// the other.
pub type Gaps = HashMap<String, HashSet<String>>;

/// `tu` with the layouts and pointer width of the other target width, or
/// `None` if the layout rules cannot be trusted for some aggregate whose
/// layout depends on the width. With it, the `Gaps` of the structs whose
/// layout depends on the width.
pub fn other_width(tu: &TranslationUnit) -> Option<(TranslationUnit, Gaps)> {
    let here = tu.pointer_size;
    let there = match here {
        8 => 4,
        4 => 8,
        _ => return None,
    };
    let defs = Defs::of(tu);
    let mut at_here = Rules {
        defs: &defs,
        clang: &tu.layouts,
        w: here,
        memo: HashMap::new(),
        padded: HashMap::new(),
    };
    let mut at_there = Rules {
        defs: &defs,
        clang: &tu.layouts,
        w: there,
        memo: HashMap::new(),
        padded: HashMap::new(),
    };
    let mut layouts = LayoutTable::new();
    for (key, clang) in &tu.layouts {
        if !key_depends_on_width(&defs, key, &mut HashSet::new()) {
            layouts.insert(key.clone(), clang.clone());
            continue;
        }
        // The rules have to give clang's answer where clang's is known
        // before their answer for the other width is taken on trust. The
        // offsets compared are the ones clang reports, in its order: a
        // typedef or a union has none.
        let mine = at_here.layout(key)?;
        if mine.size != clang.size
            || mine.align != clang.align
            || !clang.field_bit_offsets.is_empty()
            || (matches!(key, LayoutKey::Struct(_)) && mine.field_offsets != clang.field_offsets)
        {
            return None;
        }
        let mut other = at_there.layout(key)?;
        if !matches!(key, LayoutKey::Struct(_)) {
            other.field_offsets = clang.field_offsets.clone();
        }
        layouts.insert(key.clone(), other);
    }
    let mut gaps = Gaps::new();
    for rules in [&at_here, &at_there] {
        for (key, fields) in &rules.padded {
            if let LayoutKey::Struct(n) = key
                && layouts.contains_key(key)
                && key_depends_on_width(&defs, key, &mut HashSet::new())
            {
                gaps.entry(n.to_string())
                    .or_default()
                    .extend(fields.iter().cloned());
            }
        }
    }
    let mut out = tu.clone();
    out.layouts = layouts;
    out.pointer_size = there;
    Some((out, gaps))
}

#[derive(PartialEq, Clone, Copy)]
enum Tok {
    Space,
    Comment,
    Str,
    Num,
    Word,
    Punct,
}

/// F* source cut into tokens, each with its kind and its text.
fn tokens(s: &str) -> Vec<(Tok, &str)> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'';
    while i < b.len() {
        let start = i;
        let c = b[i];
        let kind = if c.is_ascii_whitespace() {
            while i < b.len() && b[i].is_ascii_whitespace() {
                i += 1;
            }
            Tok::Space
        } else if c == b'(' && b.get(i + 1) == Some(&b'*') && b.get(i + 2) != Some(&b')') {
            // Comments nest in F*.
            let mut depth = 0;
            while i < b.len() {
                if b[i] == b'(' && b.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && b.get(i + 1) == Some(&b')') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            Tok::Comment
        } else if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            Tok::Comment
        } else if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
            Tok::Str
        } else if c.is_ascii_digit() {
            while i < b.len()
                && (word(b[i])
                    || (b[i] == b'.' && b.get(i + 1).is_some_and(|d| d.is_ascii_digit())))
            {
                i += 1;
            }
            Tok::Num
        } else if word(c) {
            while i < b.len() && (word(b[i]) || b[i] == b'.') {
                i += 1;
            }
            Tok::Word
        } else {
            // Multi-byte UTF-8 stays in one token.
            i += 1;
            while i < b.len() && (b[i] & 0xC0) == 0x80 {
                i += 1;
            }
            Tok::Punct
        };
        out.push((kind, &s[start..i]));
    }
    out
}

/// A numeral's digits and its suffix (`sz`, `uy`, `R`, ...).
fn split_numeral(n: &str) -> (&str, &str) {
    let k = n
        .find(|c: char| !(c.is_ascii_hexdigit() || c == 'x' || c == '.'))
        .unwrap_or(n.len());
    // `0x1F` is all digits; `8sz` is `8` and `sz`. A hexadecimal numeral
    // whose suffix starts with a hex letter is not split, and then two of
    // them only merge if their suffixes agree anyway.
    (&n[..k], &n[k..])
}

/// One text for both widths: `wide` was emitted for 8-byte pointers and
/// `narrow` for 4-byte ones. `None` if they differ in anything but numerals,
/// comments and names. A name that differs is kept as `wide` spells it, and
/// the pair is added to `renames`: that is only an alpha-renaming if the
/// caller checks that both are names the translation defines, and that it
/// renames them consistently everywhere (see `consistent_renames`). The
/// generated helpers for an array of structs, for one, have the element size
/// in their names.
pub fn merge(wide: &str, narrow: &str, renames: &mut Vec<(String, String)>) -> Option<String> {
    if wide == narrow {
        return Some(wide.to_string());
    }
    // Declaration by declaration where the two have the same ones, so that a
    // function's body can be merged by `merge_body` rather than numeral by
    // numeral.
    let (wd, nd) = (declarations(wide), declarations(narrow));
    if wd.len() > 1 && wd.len() == nd.len() {
        let gaps = gap_offsets(&wd, &nd);
        let mut out = String::with_capacity(wide.len() * 2);
        for (w, n) in wd.iter().zip(&nd) {
            match merge_body(w, n, &gaps, renames) {
                Some(m) => out.push_str(&m),
                None => out.push_str(&merge_tokens(w, n, renames)?),
            }
        }
        return Some(out);
    }
    merge_tokens(wide, narrow, renames)
}

/// A module's text cut after each blank line: the emitter separates its
/// top-level declarations with one.
fn declarations(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find("\n\n") {
        let mut j = i + 2;
        while rest[j..].starts_with('\n') {
            j += 1;
        }
        out.push(&rest[..j]);
        rest = &rest[j..];
    }
    if !rest.is_empty() {
        out.push(rest);
    }
    out
}

/// Where the narrow translation's body of a function starts and ends in the
/// merged text: its names are the narrow ones until `rename_narrow_bodies`
/// has run.
const NARROW_START: &str = "\u{1}narrow\u{2}";
const NARROW_END: &str = "\u{1}/narrow\u{2}";

/// A Pulse function whose signatures merge and whose bodies differ: its body
/// becomes a case split on the target, each branch the proof of one width.
/// Merging the bodies numeral by numeral would also be sound, but every
/// numeral would then be a case split of its own inside one proof, which is
/// what Z3 is slow at: a seven-field struct's `conceal` took 225s that way,
/// against well under a second for either width's proof alone.
fn merge_body(
    wide: &str,
    narrow: &str,
    gaps: &GapOffsets,
    renames: &mut Vec<(String, String)>,
) -> Option<String> {
    // The declaration may start with lines of options (`#push-options`),
    // attributes (`[@@ ...]`) or qualifiers (`divergent`) for it.
    let mut decl = wide;
    while let Some((line, rest)) = decl.split_once('\n') {
        let line = line.trim_end();
        let qualifier =
            !line.is_empty() && line.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !(line.starts_with('#') || line.starts_with("[@") || qualifier) {
            break;
        }
        decl = rest;
    }
    if wide == narrow || !["ghost fn ", "fn "].iter().any(|k| decl.starts_with(k)) {
        return None;
    }
    let split = |t: &str| -> Option<(usize, usize)> {
        // The body is what lies between a `{` and a `}` alone on a line at the
        // margin, the last line of the declaration.
        let open = t.find("\n{\n")? + 3;
        let close = t.trim_end_matches('\n').rfind('\n')? + 1;
        (t[close..].trim_end_matches('\n') == "}" && open <= close).then_some((open, close))
    };
    let ((wo, wc), (no, nc)) = (split(wide)?, split(narrow)?);
    let header = merge_tokens(&wide[..wo], &narrow[..no], renames)?;
    if wide[wc..] != narrow[nc..] {
        return None;
    }
    let (wide_body, narrow_body) = with_shared_contracts(&wide[wo..wc], &narrow[no..nc]);
    // In a branch on `ptr_64` itself the prover simplifies the function's own
    // contract for that width, but not the contracts of what is called there,
    // and a guard given by the one does not match the other. A branch on a
    // variable leaves all of them as they are written.
    let split = if [wide, narrow].iter().any(|t| t.contains("unless_null")) {
        "let wide = Pulse.Lib.C.Palow.Target.ptr_64;\n  if (wide)"
    } else {
        "if (Pulse.Lib.C.Palow.Target.ptr_64)"
    };
    Some(format!(
        "{header}  {split} {{\n{}  }} else {{\n{NARROW_START}{}{NARROW_END}  }}\n{}",
        with_gap_rewrites(&wide_body, gaps, true),
        with_gap_rewrites(&narrow_body, gaps, false),
        &wide[wc..]
    ))
}

/// Where a guard on a pointer that may be NULL is opened or closed, the
/// statement names what is behind it, sizes included. The merged contracts --
/// the function's own and those of what it calls -- state those for both
/// widths, and resources match syntactically, so both bodies have to as well.
fn with_shared_contracts(wide: &str, narrow: &str) -> (String, String) {
    let (w, n) = (guard_statements(wide), guard_statements(narrow));
    let unchanged = || (wide.to_string(), narrow.to_string());
    if w.len() != n.len() {
        return unchanged();
    }
    let (mut wide_out, mut narrow_out) = (String::new(), String::new());
    for (&(guard, a), &(guard_n, b)) in w.iter().zip(&n) {
        if guard != guard_n {
            return unchanged();
        }
        let both = if guard { merge_numerals(a, b) } else { None };
        let (a, b) = both.unwrap_or((a.to_string(), b.to_string()));
        wide_out.push_str(&a);
        narrow_out.push_str(&b);
    }
    (wide_out, narrow_out)
}

/// A body cut into the statements that open or close a guard, which end with
/// the line that has their `;`, and the lines between them.
fn guard_statements(body: &str) -> Vec<(bool, &str)> {
    const GUARDS: &[&str] = &["elim_unless_null", "intro_unless_null"];
    let mut out = Vec::new();
    let (mut start, mut at, mut guard) = (0, 0, false);
    for line in body.split_inclusive('\n') {
        if !guard && GUARDS.iter().any(|g| line.trim_start().starts_with(g)) {
            if start < at {
                out.push((false, &body[start..at]));
            }
            (start, guard) = (at, true);
        }
        at += line.len();
        if guard && line.trim_end().ends_with(';') {
            out.push((true, &body[start..at]));
            (start, guard) = (at, false);
        }
    }
    if start < at {
        out.push((false, &body[start..at]));
    }
    out
}

/// The two texts with each numeral that differs replaced by the case split,
/// if they are the same but for numerals and names. The names stay.
fn merge_numerals(wide: &str, narrow: &str) -> Option<(String, String)> {
    let (a, b) = (tokens(wide), tokens(narrow));
    if a.len() != b.len() {
        return None;
    }
    let (mut w, mut n) = (String::new(), String::new());
    for (&(ka, ta), &(kb, tb)) in a.iter().zip(&b) {
        if ka == Tok::Num && kb == Tok::Num && ta != tb {
            if split_numeral(ta).1 != split_numeral(tb).1 {
                return None;
            }
            let both = format!("(if Pulse.Lib.C.Palow.Target.ptr_64 then {ta} else {tb})");
            w.push_str(&both);
            n.push_str(&both);
        } else if ka == kb && (ta == tb || ka == Tok::Word) {
            w.push_str(ta);
            n.push_str(tb);
        } else {
            return None;
        }
    }
    Some((w, n))
}

/// For each definition of bytes that belong to no member -- a struct's
/// `_padding`, what a union has past a member (`_rest_m`) -- the addresses in
/// it that differ between the widths: the wide and the narrow offset, in that
/// order.
type GapOffsets = HashMap<String, Vec<(String, String)>>;

/// These are definitions, so the merged module states their addresses as
/// `(if Pulse.Lib.C.Palow.Target.ptr_64 then .. else ..)`; the proof of one
/// width carves the bytes at that width's numeral. Matching a resource is
/// syntactic, so where a proof folds one of them it first rewrites each such
/// address into the merged form, and where it unfolds one, back.
fn gap_offsets(wd: &[&str], nd: &[&str]) -> GapOffsets {
    let addrs = |t: &str| -> Vec<String> {
        let ts: Vec<(Tok, &str)> = tokens(t)
            .into_iter()
            .filter(|(k, _)| !matches!(k, Tok::Space | Tok::Comment))
            .collect();
        ts.windows(4)
            .filter(|w| w[0].1 == "a" && w[1].1 == "+" && w[2].1 == "!" && w[3].0 == Tok::Num)
            .map(|w| w[3].1.to_string())
            .collect()
    };
    let mut out = GapOffsets::new();
    // The definition runs from its `let` at the margin to the end of the
    // declaration the emitter wrote it in.
    let def = |t: &str| -> Option<(String, usize)> {
        let mut start = 0;
        for line in t.split_inclusive('\n') {
            if let Some((name, args)) = line.strip_prefix("let ").and_then(|l| l.split_once(' '))
                && (name.ends_with("_padding") || name.contains("_rest_"))
                && args.starts_with("(a: ptr) (p: perm)")
                && args.trim_end().ends_with(": slprop =")
            {
                return Some((name.to_string(), start));
            }
            start += line.len();
        }
        None
    };
    for (w, n) in wd.iter().zip(nd) {
        let (Some((name, ws)), Some((name_n, ns))) = (def(w), def(n)) else {
            continue;
        };
        if name != name_n {
            continue;
        }
        let (aw, an) = (addrs(&w[ws..]), addrs(&n[ns..]));
        if aw.len() != an.len() {
            continue;
        }
        let pairs: Vec<(String, String)> = aw.into_iter().zip(an).filter(|(a, b)| a != b).collect();
        out.insert(name, pairs);
    }
    out
}

fn with_gap_rewrites(body: &str, gaps: &GapOffsets, wide: bool) -> String {
    let mut out = String::with_capacity(body.len());
    for line in body.split_inclusive('\n') {
        let t = line.trim_start();
        let (fold, rest) = if let Some(r) = t.strip_prefix("fold ") {
            (true, r)
        } else if let Some(r) = t.strip_prefix("unfold ") {
            (false, r)
        } else {
            out.push_str(line);
            continue;
        };
        let pairs = rest.split_once(" a ").and_then(|(name, _)| gaps.get(name));
        let Some(pairs) = pairs else {
            out.push_str(line);
            continue;
        };
        let rw = |from: &str, to: &str| format!("  rewrite each (a +! {from}) as (a +! {to});\n");
        let mut extra = String::new();
        for (w, n) in pairs {
            let lit = if wide { w } else { n };
            let both = format!("(if Pulse.Lib.C.Palow.Target.ptr_64 then {w} else {n})");
            extra += &if fold { rw(lit, &both) } else { rw(&both, lit) };
        }
        if fold {
            out.push_str(&extra);
            out.push_str(line);
        } else {
            out.push_str(line);
            out.push_str(&extra);
        }
    }
    out
}

/// The merged text with the narrow bodies' names renamed to the wide ones
/// `renames` pairs them with, and their markers removed.
pub fn rename_narrow_bodies(text: &str, renames: &[(String, String)]) -> String {
    let to_wide: HashMap<&str, &str> = renames
        .iter()
        .map(|(w, n)| (n.as_str(), w.as_str()))
        .collect();
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find(NARROW_START) {
        out.push_str(&rest[..i]);
        rest = &rest[i + NARROW_START.len()..];
        let j = rest.find(NARROW_END).unwrap_or(rest.len());
        for (k, t) in tokens(&rest[..j]) {
            match to_wide.get(t) {
                Some(w) if k == Tok::Word => out.push_str(w),
                _ => out.push_str(t),
            }
        }
        rest = &rest[(j + NARROW_END.len()).min(rest.len())..];
    }
    out.push_str(rest);
    out
}

fn merge_tokens(wide: &str, narrow: &str, renames: &mut Vec<(String, String)>) -> Option<String> {
    if wide == narrow {
        return Some(wide.to_string());
    }
    let (a, b) = (tokens(wide), tokens(narrow));
    if a.len() != b.len() {
        return None;
    }
    let mut out = String::with_capacity(wide.len() + wide.len() / 4);
    for ((ka, ta), (kb, tb)) in a.iter().zip(&b) {
        if ka != kb {
            return None;
        }
        if ta == tb || *ka == Tok::Comment {
            out.push_str(ta);
            continue;
        }
        if *ka == Tok::Word {
            renames.push((ta.to_string(), tb.to_string()));
            out.push_str(ta);
            continue;
        }
        if *ka != Tok::Num || split_numeral(ta).1 != split_numeral(tb).1 {
            return None;
        }
        out.push_str(&format!(
            "(if Pulse.Lib.C.Palow.Target.ptr_64 then {} else {})",
            ta, tb
        ));
    }
    Some(out)
}

/// The names a text defines at its top level: on a line that starts at the
/// margin, what follows `let`, `val` or `fn` after any qualifiers
/// (`inline_for_extraction`, `ghost`, `unobservable`, `rec`, ...). Comments
/// and strings are skipped, and so is anything indented, such as a `let` in a
/// function's body.
pub fn defined_names(text: &str) -> HashSet<String> {
    const QUALIFIERS: &[&str] = &[
        "inline_for_extraction",
        "noextract",
        "unfold",
        "irreducible",
        "private",
        "ghost",
        "unobservable",
        "rec",
    ];
    let mut out = HashSet::new();
    let mut at_margin = true;
    let mut words: Vec<&str> = Vec::new();
    let mut take = |words: &mut Vec<&str>| {
        let mut ws = words.iter().copied();
        let mut w = ws.next();
        while w.is_some_and(|w| QUALIFIERS.contains(&w)) {
            w = ws.next();
        }
        if matches!(w, Some("let" | "val" | "fn")) {
            let mut n = ws.next();
            while n.is_some_and(|n| matches!(n, "rec" | "ghost" | "fn")) {
                n = ws.next();
            }
            if let Some(n) = n {
                out.insert(n.to_string());
            }
        }
        words.clear();
    };
    for (k, t) in tokens(text) {
        match k {
            Tok::Space if t.contains('\n') => {
                if at_margin {
                    take(&mut words);
                }
                // The next line is at the margin unless it starts with blanks.
                at_margin = t.ends_with('\n');
                words.clear();
            }
            Tok::Space | Tok::Comment => {}
            Tok::Word if at_margin => words.push(t),
            _ if at_margin => {
                // Something other than a word: the line's definition, if any,
                // has been read up to its name already.
                take(&mut words);
                at_margin = false;
            }
            _ => {}
        }
    }
    if at_margin {
        take(&mut words);
    }
    out
}

/// Whether `renames` is a consistent renaming of names that the two
/// translations define: one wide name for each narrow name and the other way
/// round, every one of them a name of the translation, and none of them a
/// name that the other translation also defines for something else.
pub fn consistent_renames(
    renames: &[(String, String)],
    wide_defs: &HashSet<String>,
    narrow_defs: &HashSet<String>,
) -> bool {
    let mut fwd: HashMap<&str, &str> = HashMap::new();
    let mut bwd: HashMap<&str, &str> = HashMap::new();
    for (w, n) in renames {
        if !wide_defs.contains(w)
            || !narrow_defs.contains(n)
            || wide_defs.contains(n)
            || narrow_defs.contains(w)
        {
            return false;
        }
        if *fwd.entry(w).or_insert(n) != n || *bwd.entry(n).or_insert(w) != w {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numerals_become_a_choice() {
        assert_eq!(
            merge(
                "mem_split a 8sz; (* 16 *)",
                "mem_split a 4sz; (* 8 *)",
                &mut vec![]
            )
            .as_deref(),
            Some("mem_split a (if Pulse.Lib.C.Palow.Target.ptr_64 then 8sz else 4sz); (* 16 *)")
        );
    }

    #[test]
    fn anything_else_does_not_merge() {
        let mut r = vec![];
        assert_eq!(merge("a 8sz", "a 8sz b", &mut r), None);
        assert_eq!(merge("8sz", "8", &mut r), None);
        assert_eq!(merge("\"8\"", "\"4\"", &mut r), None);
        assert!(r.is_empty());
    }

    #[test]
    fn identical_texts_are_kept() {
        assert_eq!(
            merge("x 1.0R", "x 1.0R", &mut vec![]).as_deref(),
            Some("x 1.0R")
        );
    }

    #[test]
    fn only_defined_names_are_renamed() {
        let mut r = vec![];
        let m = merge("let f_24 = 24sz\nf_24", "let f_12 = 12sz\nf_12", &mut r);
        assert_eq!(
            m.as_deref(),
            Some("let f_24 = (if Pulse.Lib.C.Palow.Target.ptr_64 then 24sz else 12sz)\nf_24")
        );
        let wide = defined_names("let f_24 = 24sz");
        let narrow = defined_names("let f_12 = 12sz");
        assert!(consistent_renames(&r, &wide, &narrow));
        // A library name is not the translation's to rename.
        let mut r = vec![];
        merge("Int64.t", "Int32.t", &mut r);
        assert!(!consistent_renames(&r, &wide, &narrow));
        // Nor is a renaming that maps one name two ways.
        let r = vec![
            ("f_24".to_string(), "f_12".to_string()),
            ("f_24".to_string(), "g_12".to_string()),
        ];
        let narrow2 = defined_names("let f_12 = 1\nlet g_12 = 2");
        assert!(!consistent_renames(&r, &wide, &narrow2));
    }

    /// The translation unit clang makes of `src`, for the host's pointer width.
    fn parsed(name: &str, src: &str) -> TranslationUnit {
        let dir = std::env::temp_dir().join(format!("pal-portable-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        std::fs::write(&path, src).unwrap();
        let file = crate::vfs::absolute_file_name(path.to_str().unwrap()).unwrap();
        let ids = crate::pass::linkage::identities(std::slice::from_ref(&file)).unwrap();
        let mut fs = crate::vfs::RealFS::new();
        let (tu, _, _) =
            crate::clang::parse_file(&file, &[], &[], &[], None, &[], &ids[0], &mut fs);
        tu
    }

    fn other_layout(name: &str, src: &str, key: &str) -> Option<TypeLayout> {
        let tu = parsed(name, src);
        assert_eq!(
            tu.pointer_size, 8,
            "the tests are written for a 64-bit host"
        );
        let (other, _) = other_width(&tu)?;
        Some(other.layouts[&LayoutKey::Struct(key.into())].clone())
    }

    #[test]
    fn pointers_and_size_t_are_laid_out_for_the_other_width() {
        let l = other_layout(
            "plain.c",
            "#include <stddef.h>\n#include <stdint.h>\n\
             struct s { uint8_t t; void *p; uint64_t v; size_t n; };\n",
            "s",
        )
        .unwrap();
        assert_eq!((l.size, l.align), (24, 8));
        let offsets: Vec<u64> = l.field_offsets.iter().map(|(_, o)| *o).collect();
        assert_eq!(offsets, vec![0, 4, 8, 16]);
    }

    #[test]
    fn what_is_known_to_be_the_same_everywhere_is_laid_out_again() {
        // The members, with a pointer after them, and the size at 4 bytes.
        for (i, (decls, members, size)) in [
            ("", "uint8_t a; uint64_t b;", 24),
            ("", "const size_t *a; const uint32_t b; volatile int c;", 16),
            ("", "size_t n[2];", 12),
            (
                "typedef uint64_t u64; typedef size_t usize;",
                "u64 a; usize n;",
                16,
            ),
            ("typedef size_t S[2];", "const S a;", 12),
            ("", "uint8_t tag; int (*fn)(int); uint64_t ctx;", 24),
            ("#define K (5)\n", "char b[K];", 12),
            ("#define K (2U * 4U + 1)\n", "char b[K];", 16),
            (
                "typedef struct { uint8_t t; size_t n; } in;",
                "in a[2];",
                20,
            ),
            ("", "union { uint64_t u; void *q; } x;", 16),
            ("enum e { A, B = 7, C };", "enum e x; long long y;", 24),
            (
                "typedef struct in in_t; struct in { char c; in_t *q; };",
                "in_t i;",
                12,
            ),
            ("", "float f; double d; short s; long long l; _Bool o;", 40),
        ]
        .into_iter()
        .enumerate()
        {
            let l = other_layout(&format!("same{i}.c"), &with_pointer(decls, members), "s")
                .unwrap_or_else(|| panic!("{members}"));
            assert_eq!(l.size, size, "{members}");
        }
    }

    #[test]
    fn anything_else_is_not_laid_out_again() {
        for (i, (decls, members)) in [
            // Integers whose width the target picks.
            ("", "long d;"),
            ("", "unsigned long d;"),
            ("", "ptrdiff_t d;"),
            ("", "intptr_t d;"),
            ("", "uintptr_t d;"),
            ("", "int_fast32_t d;"),
            ("", "wchar_t d;"),
            ("typedef long word;", "word d[2];"),
            ("struct in { long d[2]; };", "struct in i;"),
            // A `size_t` the translation does not keep abstract.
            ("", "const size_t n;"),
            ("", "volatile size_t n;"),
            ("", "const size_t n[2];"),
            ("typedef const size_t csize;", "csize n;"),
            // `va_list` is a pointer on some targets only.
            ("#include <stdarg.h>\n", "va_list ap;"),
            ("", "__builtin_va_list ap;"),
            ("#include <stdarg.h>\ntypedef va_list args;", "args ap;"),
            // Enumerations.
            ("enum e { A = sizeof(void *) };", "enum e x;"),
            ("enum e { A = __SIZEOF_POINTER__ };", "enum e x;"),
            ("enum e { A = 0x80000000u };", "enum e x;"),
            ("enum e { A = 0x7fffffff, B };", "enum e x;"),
            ("enum __attribute__((packed)) e { A };", "enum e x;"),
            ("enum e : long { A };", "enum e x;"),
            ("enum e : size_t { A };", "enum e x;"),
            ("enum e { BIG = 1L << 40 };", "enum e x;"),
            // Lengths worked out for this target.
            ("", "unsigned char b[sizeof(void *)];"),
            ("", "unsigned char b[__SIZEOF_POINTER__];"),
            ("", "unsigned char b[2 * __SIZEOF_POINTER__ + 1];"),
            ("", "unsigned char b[2 * sizeof(void *)];"),
            ("", "unsigned char b[4ul + 4];"),
            ("", "unsigned char b[(unsigned)sizeof(void *) + 1];"),
            ("", "unsigned char b[(size_t)-1 > 0xffffffffu ? 8 : 4];"),
            ("typedef unsigned char pbuf[2 * sizeof(long)];", "pbuf b;"),
            ("enum { W = sizeof(void *) };", "char b[W];"),
            ("struct in { char b[sizeof(void *)]; };", "struct in i;"),
            // `typeof` hides what it stands for.
            ("", "__typeof__(unsigned char[sizeof(void *)]) b;"),
            ("unsigned char g[sizeof(void *)];", "__typeof__(g) b;"),
            ("", "__typeof__(sizeof(int)) b;"),
            // Bit-fields, named or not.
            ("", "unsigned b : 3;"),
            (
                "struct in { unsigned char a; size_t : 0; unsigned char b; };",
                "struct in i;",
            ),
            // Packing and alignment.
            ("#pragma pack(1)\n", "char c;"),
            ("", "char c; _Alignas(16) char d;"),
            ("", "char c; int d __attribute__((packed));"),
            (
                "typedef void *aptr __attribute__((aligned(16)));",
                "char c; aptr a[2];",
            ),
            (
                "struct __attribute__((packed)) in { char c; int d; };",
                "struct in i;",
            ),
            (
                "typedef struct in in_t __attribute__((aligned(16))); struct in { char c; };",
                "in_t i;",
            ),
            ("typedef struct in in_t; struct in { long d; };", "in_t i;"),
            // No size in every dialect.
            ("struct in {};", "struct in i;"),
            ("", "char b[0];"),
            // Too large for 4-byte pointers.
            ("", "char b[3][1000000000];"),
            ("typedef struct { void *p; } big[600000000];", ""),
        ]
        .into_iter()
        .enumerate()
        {
            assert!(
                other_layout(&format!("other{i}.c"), &with_pointer(decls, members), "s").is_none(),
                "{decls} {members}"
            );
        }
    }

    fn with_pointer(decls: &str, members: &str) -> String {
        format!(
            "#include <stddef.h>\n#include <stdint.h>\n{decls}\n\
             struct s {{ {members} void *p; }};\n"
        )
    }

    #[test]
    fn defined_names_are_the_top_level_ones() {
        let d = defined_names(
            "let a = 1\ninline_for_extraction let b : t = 2\nghost fn c (x: t)\n{\n  let d = 3;\n  ()\n}\n\
             (* let e = 4 *)\nval f : t\n",
        );
        let mut d: Vec<_> = d.into_iter().collect();
        d.sort();
        assert_eq!(d, vec!["a", "b", "c", "f"]);
    }

    #[test]
    fn renames_must_not_cross_definitions() {
        let defs = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<HashSet<_>>();
        let r = |w: &str, n: &str| vec![(w.to_string(), n.to_string())];
        // A one-to-one renaming of names each translation defines.
        assert!(consistent_renames(
            &r("f_24", "f_12"),
            &defs(&["f_24"]),
            &defs(&["f_12"])
        ));
        // Not a name the translation defines.
        assert!(!consistent_renames(
            &r("g_24", "g_12"),
            &defs(&["f_24"]),
            &defs(&["f_12"])
        ));
        // A name the other translation defines for something else.
        assert!(!consistent_renames(
            &r("f_24", "f_12"),
            &defs(&["f_24", "f_12"]),
            &defs(&["f_12"])
        ));
        // Two names for one.
        let two = vec![
            ("f_24".to_string(), "f_12".to_string()),
            ("g_24".to_string(), "f_12".to_string()),
        ];
        assert!(!consistent_renames(
            &two,
            &defs(&["f_24", "g_24"]),
            &defs(&["f_12"])
        ));
    }

    #[test]
    fn a_function_after_qualifier_lines_is_split_by_width() {
        let f = |n: &str| {
            format!(
                "open M\n\ndivergent\nfn f (x: t)\n  ensures pure (x == {n})\n{{\n  g {n};\n  h {n}\n}}\n"
            )
        };
        let m = merge(&f("8sz"), &f("4sz"), &mut vec![]).unwrap();
        let m = rename_narrow_bodies(&m, &[]);
        assert!(m.starts_with("open M\n\ndivergent\nfn f (x: t)\n  ensures pure (x == (if Pulse.Lib.C.Palow.Target.ptr_64 then 8sz else 4sz))\n{\n  if (Pulse.Lib.C.Palow.Target.ptr_64) {\n  g 8sz;"));
        assert!(m.contains("} else {\n  g 4sz;"));
    }

    #[test]
    fn a_guard_names_the_resource_as_the_merged_contract_does() {
        let f = |n: &str| {
            format!(
                "open M\n\nfn f (x: t)\n  requires emp\n{{\n  let r = g {n};\n  \
                 elim_unless_null r (exists* v. s_{n}_pts_to r v **\n    freeable r {n}sz);\n  \
                 intro_unless_null_null null (array_pts_to s_repr {n} null 1.0R z);\n  \
                 elim_unless_null var_p (array_pts_to s_repr {n} var_p 1.0R _);\n  \
                 intro_unless_null var_p (array_pts_to s_repr {n} var_p 1.0R _);\n  h {n}\n}}\n"
            )
        };
        let m = merge(&f("8"), &f("4"), &mut vec![]).unwrap();
        let (sz, n) = (
            "(if Pulse.Lib.C.Palow.Target.ptr_64 then 8sz else 4sz)",
            "(if Pulse.Lib.C.Palow.Target.ptr_64 then 8 else 4)",
        );
        for both in [
            format!("    freeable r {sz});\n"),
            format!("  intro_unless_null_null null (array_pts_to s_repr {n} null 1.0R z);\n"),
            format!("  elim_unless_null var_p (array_pts_to s_repr {n} var_p 1.0R _);\n"),
            format!("  intro_unless_null var_p (array_pts_to s_repr {n} var_p 1.0R _);\n"),
        ] {
            assert_eq!(m.matches(&both).count(), 2, "{both}");
        }
        for own in ["g 8;", "h 8\n", "s_8_pts_to", "g 4;", "h 4\n", "s_4_pts_to"] {
            assert_eq!(m.matches(own).count(), 1, "{own}");
        }
        let split = "{\n  let wide = Pulse.Lib.C.Palow.Target.ptr_64;\n  if (wide) {\n";
        assert!(m.contains(split));
    }

    #[test]
    fn a_proof_is_split_by_width_with_its_padding_rewritten() {
        for (def, args) in [
            ("s_padding", ""),
            ("s_padding", " (n: nat)"),
            ("u_rest_m", ""),
        ] {
            a_proof_is_split(def, args);
        }
    }

    fn a_proof_is_split(def: &str, args: &str) {
        let pad = |gap: &str| {
            format!(
                "let {def} (a: ptr) (p: perm){args} : slprop =\n  (exists* g. mem_pts_to (a +! {gap}) p g)\n\n"
            )
        };
        let body = |gap: &str, f: &str| {
            format!(
                "ghost fn s_reveal (a: ptr)\n  requires s_pts_to a\n{{\n  unfold {def} a p;\n  {f} (a +! {gap});\n  fold {def} a p;\n}}\n"
            )
        };
        let wide = pad("8sz") + &body("8sz", "use_wide");
        let narrow = pad("4sz") + &body("4sz", "use_narrow");
        let m = merge(&wide, &narrow, &mut vec![]).unwrap();
        let m = rename_narrow_bodies(&m, &[]);
        let both = "(if Pulse.Lib.C.Palow.Target.ptr_64 then 8sz else 4sz)";
        assert!(m.contains(&format!("mem_pts_to (a +! {both})")));
        assert!(m.contains("  if (Pulse.Lib.C.Palow.Target.ptr_64) {\n"));
        assert!(m.contains(&format!(
            "  unfold {def} a p;\n  rewrite each (a +! {both}) as (a +! 8sz);\n  use_wide"
        )));
        assert!(m.contains(&format!(
            "  rewrite each (a +! 4sz) as (a +! {both});\n  fold {def} a p;"
        )));
        assert!(m.contains("use_narrow"));
        assert!(!m.contains('\u{1}'));
    }
}
