//! Preserve C entity identity before name-based dependency and merge passes.
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

use crate::{
    diag::{Diagnostic, DiagnosticLevel, Diagnostics},
    ir::*,
};

#[derive(Default)]
pub struct UnitSymbols {
    pub identity: UnitIdentity,
    pub context: String,
    pub symbols: Vec<CSymbol>,
}

pub struct CSymbol {
    pub name: Rc<str>,
    pub kind: u32,
    pub signature: String,
    pub internal: bool,
    pub definition: bool,
    pub inline: bool,
    /// `_pal_ignore` omits the entity from this translation unit.
    pub ignored: bool,
    /// `_pal_admit` trusts the function's contract in this translation unit.
    pub admitted: bool,
    pub loc: Rc<SourceInfo>,
}

pub struct HeaderStatic {
    name: Rc<str>,
    context: String,
    signature: String,
    loc: Rc<SourceInfo>,
}

pub fn header_statics(units: &[(TranslationUnit, UnitSymbols)]) -> Vec<HeaderStatic> {
    if units.len() < 2 {
        return Vec::new();
    }
    units
        .iter()
        .flat_map(|(tu, symbols)| {
            symbols.symbols.iter().filter_map(|symbol| {
                (symbol.kind == 0
                    && !symbol.ignored
                    && symbol.internal
                    && symbol.definition
                    && !tu
                        .main_file_names
                        .contains(&symbol.loc.location().file_name))
                .then(|| HeaderStatic {
                    name: Rc::from(format!("{}{}", symbols.identity.prefix, symbol.name)),
                    context: symbols.context.clone(),
                    signature: symbol.signature.clone(),
                    loc: symbol.loc.clone(),
                })
            })
        })
        .collect()
}

/// Compare after elaboration, retaining all dependency names. In particular,
/// otherwise identical references to different TU-local entities must not match.
pub fn shared_header_proofs(
    tu: &TranslationUnit,
    candidates: &[HeaderStatic],
    addr_taken: &HashSet<Rc<str>>,
) -> HashMap<Rc<str>, Rc<str>> {
    let definitions: HashMap<_, _> = tu
        .decls
        .iter()
        .filter_map(|decl| match &decl.val {
            DeclT::FnDefn(defn) => Some((defn.decl.name.val.clone(), defn)),
            _ => None,
        })
        .collect();
    let mut candidates: Vec<_> = candidates.iter().collect();
    candidates.sort_by(|a, b| a.name.cmp(&b.name));
    let mut representatives = HashMap::new();
    let mut shared = HashMap::new();
    for candidate in candidates {
        let Some(defn) = definitions.get(&candidate.name) else {
            continue;
        };
        if defn.decl.is_rec || addr_taken.contains(&candidate.name) {
            continue;
        }
        let mut normalized = (*defn).clone();
        Rc::make_mut(&mut normalized.decl.name).val = Rc::from("");
        let key = (
            &candidate.context,
            &candidate.signature,
            &candidate.loc,
            normalized,
        );
        if let Some(representative) = representatives.get(&key) {
            shared.insert(candidate.name.clone(), Rc::clone(representative));
        } else {
            representatives.insert(key, candidate.name.clone());
        }
    }
    shared
}

fn error(diags: &mut Diagnostics, loc: &SourceInfo, message: impl Into<String>) {
    diags.report(Diagnostic {
        loc: loc.location().clone(),
        level: DiagnosticLevel::Error,
        msg: message.into(),
    });
}

/// The `_out` flags of the function-pointer types in a type, in order. They
/// are not part of its identity (`OutParams`), so two copies that are the same
/// type may still disagree on them. The type is read with its typedefs
/// expanded, so that two copies line up however they are spelled.
fn out_flags(ty: &Type, out: &mut Vec<Vec<bool>>) {
    match &ty.val {
        TypeT::FnPtr { args, ret, outs } => {
            out.push(outs.0.clone());
            for a in args {
                out_flags(a, out);
            }
            out_flags(ret, out);
        }
        TypeT::Pointer(t, _)
        | TypeT::FixedArray(t, _)
        | TypeT::FlexArray(t)
        | TypeT::Refine(t, _)
        | TypeT::RefineAlways(t, _)
        | TypeT::RefineUninit(t, _)
        | TypeT::RefineValue(t, ..)
        | TypeT::Plain(t)
        | TypeT::Nullable(t)
        | TypeT::Overread(t) => out_flags(t, out),
        _ => {}
    }
}

fn flags_of(ty: &Type) -> Vec<Vec<bool>> {
    let mut out = Vec::new();
    out_flags(ty, &mut out);
    out
}

fn type_out_flags(ty: &Rc<Type>, aliases: &HashMap<Rc<str>, Rc<Type>>) -> Vec<Vec<bool>> {
    flags_of(&normalize_type(ty, aliases, &mut Bound::new()))
}

fn decl_out_flags(decl: &DeclT, aliases: &HashMap<Rc<str>, Rc<Type>>) -> Vec<Vec<bool>> {
    match decl {
        DeclT::Typedef(d) => type_out_flags(&d.body, aliases),
        DeclT::StructDefn(StructDefn { fields, .. })
        | DeclT::UnionDefn(UnionDefn { fields, .. }) => fields
            .iter()
            .flat_map(|f| type_out_flags(&f.val.logical_type(&f.loc), aliases))
            .collect(),
        _ => Vec::new(),
    }
}

/// Whether two copies of one type say the same about `_out`. A copy whose
/// parameters are not written out (`__typeof__(f) *`) has no flags, and is
/// called as if none were `_out`.
fn outs_agree(a: &[Vec<bool>], b: &[Vec<bool>]) -> bool {
    a.iter().zip(b).all(|(x, y)| {
        x == y || (x.is_empty() && !y.contains(&true)) || (y.is_empty() && !x.contains(&true))
    })
}

fn out_disagreement(diags: &mut Diagnostics, loc: &SourceInfo, what: &str, name: &str) {
    // Every file takes a global's type from the same declaration, picked by
    // what it is rather than where (`canonical_globals`).
    let used = if what == "declarations" {
        "all files use the same one of them, whatever the order of the files"
    } else {
        "which one is used depends on the order of the files"
    };
    diags.report(Diagnostic {
        loc: loc.location().clone(),
        level: DiagnosticLevel::Warning,
        msg: format!(
            "the {} of `{}` in different files disagree on which parameters of a \
             function-pointer type are `_out`; {}",
            what, name, used
        ),
    });
}

#[derive(Clone, Default)]
pub struct UnitIdentity {
    pub logical_path: String,
    pub prefix: String,
}

fn prefix(path: &str) -> String {
    // Hash a logical path, never contents: identical files are distinct TUs.
    let mut hash = 0xcbf29ce484222325u64;
    for byte in path.bytes() {
        hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
    }
    format!("__pal_tu_{hash:016x}_")
}

/// The source name of a function, without the prefix `prepare` gives a
/// TU-local entity when there is more than one translation unit. Source names
/// cannot carry the prefix themselves: it is reserved.
pub fn source_name(name: &str) -> &str {
    name.strip_prefix("__pal_tu_")
        .and_then(|rest| {
            rest.get(17..)
                .filter(|_| rest.as_bytes().get(16) == Some(&b'_'))
        })
        .unwrap_or(name)
}

pub fn identities(files: &[String]) -> Result<Vec<UnitIdentity>, String> {
    if files.len() < 2 {
        return Ok(vec![UnitIdentity::default(); files.len()]);
    }
    let paths = files
        .iter()
        .map(|file| {
            std::fs::canonicalize(file)
                .map_err(|e| format!("cannot establish translation-unit identity for {file}: {e}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut root = paths[0].parent().ok_or("input has no parent directory")?;
    for path in &paths {
        while !path.parent().is_some_and(|p| p.starts_with(root)) {
            root = root
                .parent()
                .ok_or("inputs have no common source ancestor")?;
        }
    }
    let mut canonical = HashSet::new();
    let mut hashes = HashMap::new();
    let mut result = Vec::new();
    for path in &paths {
        if !canonical.insert(path) {
            return Err(format!(
                "duplicate selected translation unit: {}",
                path.display()
            ));
        }
        let mut relative = path.strip_prefix(root).unwrap();
        // A file name no other input has identifies the unit by itself, so
        // that selecting other files does not rename its entities.
        if paths
            .iter()
            .filter(|p| p.file_name() == path.file_name())
            .count()
            == 1
        {
            relative = std::path::Path::new(relative.file_name().unwrap());
        }
        let logical_path = relative
            .components()
            .map(|c| {
                c.as_os_str()
                    .to_str()
                    .ok_or("non-UTF-8 translation-unit path")
            })
            .collect::<Result<Vec<_>, _>>()?
            .join("/");
        let prefix = prefix(&logical_path);
        if hashes
            .insert(prefix.clone(), logical_path.clone())
            .is_some()
        {
            return Err("translation-unit identity hash collision".into());
        }
        result.push(UnitIdentity {
            logical_path,
            prefix,
        });
    }
    Ok(result)
}

fn compatible_signature(a: &CSymbol, b: &CSymbol) -> bool {
    if a.kind != b.kind {
        return false;
    }
    if a.signature == b.signature {
        return true;
    }
    // Complete a one-dimensional external object array, never a nested
    // declarator or a function signature.
    if a.kind == 1 {
        for (incomplete, complete) in [(&a.signature, &b.signature), (&b.signature, &a.signature)] {
            if let Some(element) = incomplete.strip_suffix("[]")
                && !element.contains(['(', '['])
                && let Some(size) = complete.strip_prefix(element)
                && let Some(size) = size.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
                && !size.is_empty()
                && size.bytes().all(|c| c.is_ascii_digit())
            {
                return true;
            }
        }
    }
    false
}

pub(crate) fn normalize_type(
    ty: &Rc<Type>,
    aliases: &HashMap<Rc<str>, Rc<Type>>,
    seen: &mut Bound,
) -> Rc<Type> {
    if let TypeT::TypeRef(TypeRefKind::Typedef(name)) = &ty.val
        && let Some(body) = aliases.get(&name.val)
        && seen.insert(name.val.clone())
    {
        let result = normalize_type(body, aliases, seen);
        seen.remove(&name.val);
        return result;
    }
    let mut result = ty.clone();
    match &mut Rc::make_mut(&mut result).val {
        TypeT::Pointer(t, _)
        | TypeT::FixedArray(t, _)
        | TypeT::FlexArray(t)
        | TypeT::Plain(t)
        | TypeT::Nullable(t)
        | TypeT::Overread(t)
        | TypeT::Refine(t, _)
        | TypeT::RefineAlways(t, _)
        | TypeT::RefineUninit(t, _) => {
            *t = normalize_type(t, aliases, seen);
        }
        TypeT::RefineValue(t, _, binding, _) => {
            *t = normalize_type(t, aliases, seen);
            *binding = normalize_type(binding, aliases, seen);
        }
        TypeT::FnPtr { args, ret, .. } => {
            for arg in args {
                *arg = normalize_type(arg, aliases, seen);
            }
            *ret = normalize_type(ret, aliases, seen);
        }
        _ => {}
    }
    result
}

pub fn prepare(units: &mut [(TranslationUnit, UnitSymbols)], diags: &mut Diagnostics) {
    let multiple = units.len() > 1;
    let mut entities: HashMap<(u32, Rc<str>), Vec<(usize, &CSymbol, &str)>> = HashMap::new();
    for (index, (_, symbols)) in units.iter().enumerate() {
        if multiple {
            debug_assert_eq!(
                symbols.identity.prefix,
                prefix(&symbols.identity.logical_path)
            );
        }
        for symbol in &symbols.symbols {
            if symbol.name.starts_with("__pal_block_") {
                error(diags, &symbol.loc, "reserved block object identity prefix");
            }
            if symbol.name.starts_with("__pal_tu_") {
                error(
                    diags,
                    &symbol.loc,
                    "reserved translation-unit identity prefix",
                );
            }
            if symbol.internal {
                continue;
            }
            // Functions and objects share the C linker namespace.
            let kind = if symbol.kind <= 1 || symbol.kind == 5 {
                0
            } else {
                symbol.kind
            };
            let key = (kind, symbol.name.clone());
            let previous_symbols = entities.entry(key).or_default();
            for (previous_unit, previous, context) in previous_symbols.iter() {
                if *previous_unit != index {
                    // Like a contract, these markers belong to the entity, so
                    // every translation unit must agree on them: put them in
                    // a shared header.
                    if previous.ignored != symbol.ignored {
                        error(
                            diags,
                            &symbol.loc,
                            format!(
                                "inconsistent _pal_ignore on {} across translation units",
                                symbol.name
                            ),
                        );
                    }
                    if previous.admitted != symbol.admitted {
                        error(
                            diags,
                            &symbol.loc,
                            format!(
                                "inconsistent _pal_admit on {} across translation units",
                                symbol.name
                            ),
                        );
                    }
                    if !compatible_signature(previous, symbol) {
                        error(
                            diags,
                            &symbol.loc,
                            format!("incompatible C declarations for {}", symbol.name),
                        );
                    }
                    if symbol.kind <= 1 && *context != symbols.context {
                        error(
                            diags,
                            &symbol.loc,
                            format!("incompatible compilation contexts for {}", symbol.name),
                        );
                    }
                    if symbol.definition
                        && previous.definition
                        && !(symbol.kind == 0
                            && symbol.inline
                            && previous.inline
                            && symbol.loc == previous.loc)
                    {
                        error(
                            diags,
                            &symbol.loc,
                            format!("conflicting external definitions of {}", symbol.name),
                        );
                    }
                }
            }
            previous_symbols.push((index, symbol, &symbols.context));
        }
    }
    for (tu, symbols) in units.iter_mut() {
        let prefix = &symbols.identity.prefix;
        let names: HashMap<_, _> = if multiple {
            symbols
                .symbols
                .iter()
                .filter(|s| s.internal)
                .map(|s| {
                    (
                        s.name.clone(),
                        Rc::<str>::from(format!("{prefix}{}", s.name)),
                    )
                })
                .collect()
        } else {
            HashMap::new()
        };
        // An antiquotation `$(f)` parses as a variable; C resolves a function
        // name to the function, so the annotation does too.
        let functions: HashSet<Rc<str>> = tu
            .decls
            .iter()
            .filter_map(|d| match &d.val {
                DeclT::FnDefn(d) => Some(d.decl.name.val.clone()),
                DeclT::FnDecl(d) => Some(d.name.val.clone()),
                _ => None,
            })
            .collect();
        let mut renamer = Renamer {
            names: &names,
            functions: &functions,
            reserve: multiple,
            diags,
            raw_reference: false,
            shadowed: Bound::new(),
            shadow_reference: false,
            in_pulse: false,
        };
        for decl in &mut tu.decls {
            renamer.decl(decl);
        }
    }
    // Named type/Pulse definitions cannot safely be chosen by input order.
    // Equal copies from common headers are harmless; differing representations
    // or annotations require a separately supported representation.
    let mut definitions = HashMap::new();
    let mut globals: HashMap<Rc<str>, Vec<(usize, Rc<Type>, &GlobalVar)>> = HashMap::new();
    let mut incompatible_globals = HashSet::new();
    let unit_aliases: Vec<HashMap<Rc<str>, Rc<Type>>> = units
        .iter()
        .map(|(tu, _)| {
            tu.decls
                .iter()
                .filter_map(|d| match &d.val {
                    DeclT::Typedef(d) if !d.is_pointer_view => {
                        Some((d.name.val.clone(), d.body.clone()))
                    }
                    _ => None,
                })
                .collect()
        })
        .collect();
    for (index, (tu, _)) in units.iter().enumerate() {
        let aliases = &unit_aliases[index];
        for decl in &tu.decls {
            if let DeclT::GlobalVar(global) = &decl.val {
                let ty = normalize_type(&global.ty, aliases, &mut Bound::new());
                let previous = globals.entry(global.name.val.clone()).or_default();
                for (unit, old_ty, old) in previous.iter() {
                    let array_compatible = match (&old_ty.val, &ty.val) {
                        (TypeT::FlexArray(a), TypeT::FixedArray(b, _))
                        | (TypeT::FixedArray(a, _), TypeT::FlexArray(b))
                        | (TypeT::Pointer(a, PointerKind::Array), TypeT::FixedArray(b, _))
                        | (TypeT::FixedArray(a, _), TypeT::Pointer(b, PointerKind::Array)) => {
                            a == b
                        }
                        _ => false,
                    };
                    if *unit != index
                        && ((old_ty != &ty && !array_compatible)
                            || old.is_enum_constant != global.is_enum_constant)
                    {
                        incompatible_globals.insert(global.name.val.clone());
                        error(
                            diags,
                            &decl.loc,
                            format!(
                                "incompatible translated object declarations of {}",
                                global.name.val
                            ),
                        );
                    } else if *unit != index && !outs_agree(&flags_of(old_ty), &flags_of(&ty)) {
                        out_disagreement(diags, &decl.loc, "declarations", &global.name.val);
                    }
                }
                previous.push((index, ty, global));
            }
            let key = match &decl.val {
                DeclT::Typedef(d) => Some((0, d.name.val.clone())),
                DeclT::StructDefn(d) => Some((1, d.name.val.clone())),
                DeclT::UnionDefn(d) => Some((2, d.name.val.clone())),
                DeclT::FnDefn(d) => Some((3, d.decl.name.val.clone())),
                DeclT::IncludeDecl(d) => Some((4, d.module_name.clone())),
                DeclT::OpaqueTypeDecl(d) => Some((5, d.name.val.clone())),
                DeclT::LetDecl(d) => Some((6, d.name.val.clone())),
                _ => None,
            };
            if let Some(key) = key {
                // A typedef is compared by the type it denotes: glibc's
                // <stdio.h> declares `va_list` as `__gnuc_va_list` while
                // clang's <stdarg.h> uses `__builtin_va_list`, the same type.
                let alias = match &decl.val {
                    DeclT::Typedef(d) => Some((
                        d.is_pointer_view,
                        normalize_type(&d.body, aliases, &mut Bound::new()),
                    )),
                    _ => None,
                };
                if let Some((previous_unit, previous, previous_alias)) = definitions.get(&key) {
                    if (*previous_unit != index || key.0 <= 2)
                        && *previous != &decl.val
                        && (alias.is_none() || *previous_alias != alias)
                    {
                        error(
                            diags,
                            &decl.loc,
                            format!("incompatible translated definitions of {}", key.1),
                        );
                    } else if *previous_unit != index
                        && !outs_agree(
                            &decl_out_flags(*previous, &unit_aliases[*previous_unit]),
                            &decl_out_flags(&decl.val, aliases),
                        )
                    {
                        out_disagreement(diags, &decl.loc, "definitions", &key.1);
                    }
                } else {
                    definitions.insert(key, (index, &decl.val, alias));
                }
            }
        }
    }
    // Retain an original type representation rather than erasing typedef
    // semantics before elaboration. Relative TU paths break equivalent ties.
    let canonical_globals: HashMap<_, _> = globals
        .iter()
        .filter_map(|(name, entries)| {
            let first_unit = entries[0].0;
            if incompatible_globals.contains(name)
                || entries.iter().all(|(unit, _, _)| *unit == first_unit)
            {
                return None;
            }
            let preferred = entries
                .iter()
                .min_by_key(|(unit, normalized, global)| {
                    (
                        !matches!(normalized.val, TypeT::FixedArray(_, _)),
                        global.init.is_none(),
                        global.is_extern,
                        &units[*unit].1.identity.logical_path,
                        global.ty.to_string(),
                    )
                })
                .unwrap();
            Some((name.clone(), preferred.2.ty.clone()))
        })
        .collect();
    for (tu, _) in units.iter_mut() {
        for decl in &mut tu.decls {
            if let DeclT::GlobalVar(global) = &mut decl.val
                && let Some(ty) = canonical_globals.get(&global.name.val)
            {
                global.ty = ty.clone();
            }
        }
    }
}

type Bound = HashSet<Rc<str>>;

struct Renamer<'a> {
    names: &'a HashMap<Rc<str>, Rc<str>>,
    functions: &'a HashSet<Rc<str>>,
    reserve: bool,
    diags: &'a mut Diagnostics,
    raw_reference: bool,
    shadowed: Bound,
    shadow_reference: bool,
    in_pulse: bool,
}

impl Renamer<'_> {
    fn bind(&mut self, scope: &mut Bound, name: &Ident) {
        if name.val.starts_with("__pal_block_") {
            error(
                self.diags,
                &name.loc,
                "reserved block object identity prefix in binding",
            );
        }
        if self.reserve && name.val.starts_with("__pal_tu_") {
            error(
                self.diags,
                &name.loc,
                "reserved translation-unit identity prefix in binding",
            );
        }
        scope.insert(name.val.clone());
    }

    fn name(&mut self, name: &mut Rc<Ident>, bound: &Bound) {
        if self.in_pulse && self.shadowed.contains(&name.val) {
            self.shadow_reference = true;
        }
        if !bound.contains(&name.val) {
            if let Some(replacement) = self.names.get(&name.val) {
                Rc::make_mut(name).val = replacement.clone();
            }
        }
    }

    fn ty(&mut self, ty: &mut Rc<Type>, bound: &Bound) {
        match &mut Rc::make_mut(ty).val {
            TypeT::Pointer(t, _)
            | TypeT::FixedArray(t, _)
            | TypeT::FlexArray(t)
            | TypeT::Plain(t)
            | TypeT::Nullable(t)
            | TypeT::Overread(t) => self.ty(t, bound),
            TypeT::FnPtr { args, ret, .. } => {
                for a in args {
                    self.ty(a, bound);
                }
                self.ty(ret, bound);
            }
            TypeT::Refine(t, p) | TypeT::RefineAlways(t, p) | TypeT::RefineUninit(t, p) => {
                self.ty(t, bound);
                self.expr(p, bound);
            }
            TypeT::RefineValue(t, name, binding, p) => {
                self.ty(t, bound);
                self.ty(binding, bound);
                let mut nested = bound.clone();
                self.bind(&mut nested, name);
                self.expr(p, &nested);
            }
            TypeT::Void
            | TypeT::Bool
            | TypeT::Int { .. }
            | TypeT::Float { .. }
            | TypeT::SizeT
            | TypeT::PtrdiffT
            | TypeT::SpecInt
            | TypeT::SpecNat
            | TypeT::SLProp
            | TypeT::TypeRef(_)
            | TypeT::Unknown
            | TypeT::Error => {}
        }
    }

    fn pulse(&mut self, code: &mut InlinePulseCode, bound: &Bound) -> Bound {
        let previous = self.in_pulse;
        self.in_pulse = true;
        let mut scope = bound.clone();
        for token in &mut code.tokens {
            match token {
                InlinePulseToken::RValueAntiquot { expr, .. }
                | InlinePulseToken::LValueAntiquot { expr, .. } => self.expr(expr, &scope),
                InlinePulseToken::TypeAntiquot { ty, .. }
                | InlinePulseToken::FieldAntiquot { ty, .. }
                | InlinePulseToken::AuxFnAntiquot { ty, .. } => self.ty(ty, &scope),
                InlinePulseToken::Declare { ident, ty, .. } => {
                    self.ty(ty, &scope);
                    self.bind(&mut scope, ident);
                }
                InlinePulseToken::WitnessAntiquot(_) => {}
                InlinePulseToken::Verbatim(text) => {
                    // Raw F* module names are not C references. Do not silently
                    // bind an old unqualified module to another TU's entity.
                    let text: &str = &text.text.val;
                    if ["Func_", "Global_", "Funcptr_"].iter().any(|p| {
                        text.strip_prefix(p)
                            .is_some_and(|name| self.names.contains_key(name))
                    }) {
                        // Verbatim fragments do not carry a C source range;
                        // the containing declaration is diagnosed below.
                        self.raw_reference = true;
                    }
                }
            }
        }
        self.in_pulse = previous;
        scope
    }

    fn exprs(&mut self, exprs: &mut Exprs, bound: &Bound) {
        for e in exprs {
            self.expr(e, bound);
        }
    }

    fn expr(&mut self, expr: &mut Rc<Expr>, bound: &Bound) {
        let e = Rc::make_mut(expr);
        if let ExprT::Var(n) = &e.val {
            let target = self.names.get(&n.val).unwrap_or(&n.val);
            if !bound.contains(&n.val) && self.functions.contains(target) {
                e.val = ExprT::FnRef(n.clone());
            }
        }
        match &mut e.val {
            ExprT::Var(n) | ExprT::FnRef(n) => self.name(n, bound),
            ExprT::FnCall(n, args) => {
                self.name(n, bound);
                self.exprs(args, bound);
            }
            ExprT::FnPtrCall(f, args) => {
                self.expr(f, bound);
                self.exprs(args, bound);
            }
            ExprT::IntLit(_, t)
            | ExprT::FloatLit(_, t)
            | ExprT::Malloc(t)
            | ExprT::Calloc(t)
            | ExprT::SizeOf(t)
            | ExprT::AlignOf(t)
            | ExprT::Error(t) => self.ty(t, bound),
            ExprT::InlinePulse(code, t) => {
                self.pulse(Rc::make_mut(code), bound);
                self.ty(t, bound);
            }
            ExprT::GhostSeq(code, e) => {
                self.pulse(Rc::make_mut(code), bound);
                self.expr(e, bound);
            }
            ExprT::Cast(e, t)
            | ExprT::MallocArray(t, e)
            | ExprT::CallocArray(t, e)
            | ExprT::MallocFlex(t, e)
            | ExprT::CallocFlex(t, e)
            | ExprT::MemsetZero(t, e)
            | ExprT::MemsetFill(t, e, _)
            | ExprT::ContainerOf(e, t, _) => {
                self.expr(e, bound);
                self.ty(t, bound);
            }
            ExprT::Forall(n, t, trigs, e) | ExprT::Exists(n, t, trigs, e) => {
                self.ty(t, bound);
                let mut nested = bound.clone();
                self.bind(&mut nested, n);
                for tr in trigs.iter_mut().flatten() {
                    self.expr(tr, &nested);
                }
                self.expr(e, &nested);
            }
            ExprT::ArrayInit { elem_ty, elems, .. } => {
                self.ty(elem_ty, bound);
                self.exprs(elems, bound);
            }
            ExprT::Memset(t, a, b, c) => {
                self.ty(t, bound);
                self.expr(a, bound);
                self.expr(b, bound);
                self.expr(c, bound);
            }
            ExprT::Deref(e)
            | ExprT::Member(e, _)
            | ExprT::VAttr(_, e)
            | ExprT::Ref(e)
            | ExprT::UnOp(_, e)
            | ExprT::Live(e)
            | ExprT::Unchanged(e)
            | ExprT::Old(e)
            | ExprT::Free(e)
            | ExprT::PreIncr(e)
            | ExprT::PostIncr(e)
            | ExprT::PreDecr(e)
            | ExprT::PostDecr(e)
            | ExprT::UnionInit(_, _, e) => self.expr(e, bound),
            ExprT::Index(a, b) | ExprT::BinOp(_, a, b) | ExprT::AssignExpr(a, b) => {
                self.expr(a, bound);
                self.expr(b, bound);
            }
            ExprT::Cond(a, b, c) => {
                self.expr(a, bound);
                self.expr(b, bound);
                self.expr(c, bound);
            }
            ExprT::StructInit(_, fields) => {
                for (_, e) in fields {
                    self.expr(e, bound);
                }
            }
            ExprT::BoolLit(_) => {}
        }
    }

    fn stmts(&mut self, stmts: &mut Stmts, outer: &Bound) {
        let mut scope = outer.clone();
        for stmt in stmts {
            match &mut Rc::make_mut(stmt).val {
                StmtT::Decl(n, t) => {
                    if self.names.contains_key(&n.val) {
                        self.shadowed.insert(n.val.clone());
                    }
                    self.ty(t, &scope);
                    self.bind(&mut scope, n);
                }
                StmtT::Let(n, t, e) => {
                    if self.names.contains_key(&n.val) {
                        self.shadowed.insert(n.val.clone());
                    }
                    self.ty(t, &scope);
                    // A C local's scope includes its initializer.
                    self.bind(&mut scope, n);
                    self.expr(e, &scope);
                }
                StmtT::DeclStackArray {
                    name,
                    elem_type,
                    size,
                } => {
                    if self.names.contains_key(&name.val) {
                        self.shadowed.insert(name.val.clone());
                    }
                    self.ty(elem_type, &scope);
                    self.expr(size, &scope);
                    self.bind(&mut scope, name);
                }
                StmtT::Call(e) | StmtT::Assert(e) | StmtT::Return(Some(e)) => self.expr(e, &scope),
                StmtT::Assign(a, b) => {
                    self.expr(a, &scope);
                    self.expr(b, &scope);
                }
                StmtT::If {
                    cond,
                    then_branch,
                    else_branch,
                    ensures,
                } => {
                    self.expr(cond, &scope);
                    self.exprs(Rc::make_mut(ensures), &scope);
                    self.stmts(Rc::make_mut(then_branch), &scope);
                    self.stmts(Rc::make_mut(else_branch), &scope);
                }
                StmtT::While {
                    cond,
                    inv,
                    requires,
                    ensures,
                    body,
                } => {
                    self.expr(cond, &scope);
                    self.exprs(Rc::make_mut(inv), &scope);
                    self.exprs(Rc::make_mut(requires), &scope);
                    self.exprs(Rc::make_mut(ensures), &scope);
                    self.stmts(Rc::make_mut(body), &scope);
                }
                StmtT::Match {
                    scrutinee,
                    branches,
                    default_branch,
                    ensures,
                } => {
                    self.expr(scrutinee, &scope);
                    self.exprs(Rc::make_mut(ensures), &scope);
                    for branch in Rc::make_mut(branches) {
                        let branch = Rc::make_mut(branch);
                        self.exprs(Rc::make_mut(&mut branch.patterns), &scope);
                        self.stmts(Rc::make_mut(&mut branch.body), &scope);
                    }
                    self.stmts(Rc::make_mut(default_branch), &scope);
                }
                StmtT::GhostStmt(code) => {
                    scope = self.pulse(Rc::make_mut(code), &scope);
                }
                StmtT::Label { ensures, .. } => self.exprs(Rc::make_mut(ensures), &scope),
                StmtT::GotoBlock { body, ensures, .. } => {
                    self.exprs(Rc::make_mut(ensures), &scope);
                    self.stmts(Rc::make_mut(body), &scope);
                }
                StmtT::Break
                | StmtT::Continue
                | StmtT::Return(None)
                | StmtT::Goto(_)
                | StmtT::ScopeEnd(_)
                | StmtT::Error => {}
            }
        }
    }

    fn function(&mut self, d: &mut FnDecl) -> Bound {
        let mut scope = Bound::new();
        self.name(&mut d.name, &scope);
        for arg in &d.args {
            if let Some(n) = &arg.name {
                self.bind(&mut scope, n);
            }
        }
        for arg in &d.ghost_args {
            self.bind(&mut scope, &arg.name);
        }
        self.ty(&mut d.ret_type, &scope);
        for arg in &mut d.args {
            self.ty(&mut arg.ty, &scope);
        }
        for arg in &mut d.ghost_args {
            self.ty(&mut arg.ty, &scope);
        }
        self.exprs(&mut d.requires, &scope);
        self.exprs(&mut d.ensures, &scope);
        if let Some(e) = &mut d.decreases {
            self.expr(e, &scope);
        }
        scope
    }

    fn decl(&mut self, decl: &mut Decl) {
        self.shadowed.clear();
        let scope = Bound::new();
        match &mut decl.val {
            DeclT::FnDefn(d) => {
                let scope = self.function(&mut d.decl);
                self.stmts(&mut d.body, &scope);
            }
            DeclT::FnDecl(d) => {
                self.function(d);
            }
            DeclT::GlobalVar(d) => {
                self.name(&mut d.name, &scope);
                self.ty(&mut d.ty, &scope);
                if let Some(e) = &mut d.init {
                    self.expr(e, &scope);
                }
            }
            DeclT::Typedef(d) => self.ty(&mut d.body, &scope),
            DeclT::StructDefn(d) => {
                self.ty(&mut d.refines, &scope);
                for f in &mut d.fields {
                    match &mut f.val {
                        FieldT::Plain { ty, .. } | FieldT::BitField { ty, .. } => {
                            self.ty(ty, &scope)
                        }
                    }
                }
            }
            DeclT::UnionDefn(d) => {
                for f in &mut d.fields {
                    match &mut f.val {
                        FieldT::Plain { ty, .. } | FieldT::BitField { ty, .. } => {
                            self.ty(ty, &scope)
                        }
                    }
                }
            }
            DeclT::IncludeDecl(d) => {
                self.pulse(&mut d.code, &scope);
            }
            DeclT::OpaqueTypeDecl(d) => {
                self.pulse(&mut d.code, &scope);
            }
            DeclT::LetDecl(d) => {
                let mut scope = scope;
                for arg in &d.params {
                    if let Some(n) = &arg.name {
                        self.bind(&mut scope, n);
                    }
                }
                self.ty(&mut d.ret_type, &scope);
                for arg in &mut d.params {
                    self.ty(&mut arg.ty, &scope);
                }
                self.exprs(&mut d.requires, &scope);
                self.exprs(&mut d.ensures, &scope);
                self.expr(&mut d.body, &scope);
            }
            DeclT::StructDecl(_) => {}
        }
        if self.raw_reference {
            error(
                self.diags,
                &decl.loc,
                "raw Pulse reference to a TU-local C entity; use a C antiquotation",
            );
            self.raw_reference = false;
        }
        if self.shadow_reference {
            error(
                self.diags,
                &decl.loc,
                "shadowed TU-local name in C antiquotation is unsupported after block flattening",
            );
            self.shadow_reference = false;
        }
    }
}
