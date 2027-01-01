use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::{
    diag::{Diagnostic, DiagnosticLevel, Diagnostics},
    env::Env,
    ir::*,
    mayberc::MaybeRc,
    pass::linkage::normalize_type,
};

fn report(diags: &mut Diagnostics, msg: String, loc: &SourceInfo) {
    diags.report(Diagnostic {
        loc: loc.location().clone(),
        level: DiagnosticLevel::Error,
        msg,
    });
}

fn types_match(env: &Env, decl: &FnDecl, defn: &FnDecl, ptr_bits: u32) -> bool {
    // `size_t` and `ptrdiff_t` are the same C types as the integers of the
    // pointer's width, which clang has already let a redeclaration spell.
    fn same(env: &Env, a: MaybeRc<Type>, b: MaybeRc<Type>, ptr_bits: u32) -> bool {
        let (a, b) = (env.vtype_whnf(a), env.vtype_whnf(b));
        match (&a.val, &b.val) {
            (TypeT::SizeT, TypeT::Int { signed, width })
            | (TypeT::Int { signed, width }, TypeT::SizeT) => !*signed && *width == ptr_bits,
            (TypeT::PtrdiffT, TypeT::Int { signed, width })
            | (TypeT::Int { signed, width }, TypeT::PtrdiffT) => *signed && *width == ptr_bits,
            (TypeT::Pointer(x, k), TypeT::Pointer(y, l)) => {
                k == l && same(env, x.clone().into(), y.clone().into(), ptr_bits)
            }
            _ => env.vtype_eq(a, b),
        }
    }
    decl.args.len() == defn.args.len()
        && decl
            .args
            .iter()
            .zip(&defn.args)
            .all(|(a, b)| same(env, a.ty.clone().into(), b.ty.clone().into(), ptr_bits))
        && same(
            env,
            decl.ret_type.clone().into(),
            defn.ret_type.clone().into(),
            ptr_bits,
        )
}

fn is_type_annotation(ty: &Type) -> bool {
    matches!(
        ty.val,
        TypeT::Refine(..)
            | TypeT::RefineAlways(..)
            | TypeT::RefineUninit(..)
            | TypeT::RefineValue(..)
            | TypeT::Plain(..)
            | TypeT::Nullable(..)
            | TypeT::Overread(..)
    )
}

/// Whether a type, as written, carries a PAL annotation (`_plain`,
/// `_nullable`, `_pal_overread` or a refinement) anywhere. Typedef bodies are
/// not expanded: every declaration naming a typedef shares what it says.
fn has_type_annotation(ty: &Type) -> bool {
    match &ty.val {
        _ if is_type_annotation(ty) => true,
        TypeT::Pointer(inner, _) | TypeT::FixedArray(inner, _) | TypeT::FlexArray(inner) => {
            has_type_annotation(inner)
        }
        TypeT::FnPtr { args, ret } => {
            args.iter().any(|a| has_type_annotation(a)) || has_type_annotation(ret)
        }
        _ => false,
    }
}

/// Whether two declarations' types carry the same annotations in the same
/// places. The C types themselves are not compared: clang has already checked
/// that they are compatible, and they may be spelled through different
/// typedefs.
fn annotations_agree(a: &Type, b: &Type) -> bool {
    match (&a.val, &b.val) {
        (TypeT::Refine(x, p), TypeT::Refine(y, q))
        | (TypeT::RefineAlways(x, p), TypeT::RefineAlways(y, q))
        | (TypeT::RefineUninit(x, p), TypeT::RefineUninit(y, q)) => {
            p == q && annotations_agree(x, y)
        }
        (TypeT::RefineValue(x, n, t, p), TypeT::RefineValue(y, m, u, q)) => {
            n == m && t == u && p == q && annotations_agree(x, y)
        }
        (TypeT::Plain(x), TypeT::Plain(y))
        | (TypeT::Nullable(x), TypeT::Nullable(y))
        | (TypeT::Overread(x), TypeT::Overread(y)) => annotations_agree(x, y),
        _ if is_type_annotation(a) || is_type_annotation(b) => false,
        (TypeT::Pointer(x, _), TypeT::Pointer(y, _))
        | (TypeT::FixedArray(x, _), TypeT::FixedArray(y, _))
        | (TypeT::FlexArray(x), TypeT::FlexArray(y)) => annotations_agree(x, y),
        (TypeT::FnPtr { args: xs, ret: x }, TypeT::FnPtr { args: ys, ret: y }) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| annotations_agree(x, y))
                && annotations_agree(x, y)
        }
        _ => !has_type_annotation(a) && !has_type_annotation(b),
    }
}

/// Whether `a` carries every annotation that `b` does, in the same place.
fn annotations_extend(a: &Type, b: &Type) -> bool {
    fn peel<'a>(mut ty: &'a Type) -> (Vec<&'a TypeT>, &'a Type) {
        let mut annotations = Vec::new();
        while is_type_annotation(ty) {
            annotations.push(&ty.val);
            ty = match &ty.val {
                TypeT::Plain(t)
                | TypeT::Nullable(t)
                | TypeT::Overread(t)
                | TypeT::Refine(t, _)
                | TypeT::RefineAlways(t, _)
                | TypeT::RefineUninit(t, _)
                | TypeT::RefineValue(t, ..) => t,
                _ => break,
            };
        }
        (annotations, ty)
    }
    let same = |x: &TypeT, y: &TypeT| match (x, y) {
        (TypeT::Plain(_), TypeT::Plain(_))
        | (TypeT::Nullable(_), TypeT::Nullable(_))
        | (TypeT::Overread(_), TypeT::Overread(_)) => true,
        (TypeT::Refine(_, p), TypeT::Refine(_, q))
        | (TypeT::RefineAlways(_, p), TypeT::RefineAlways(_, q))
        | (TypeT::RefineUninit(_, p), TypeT::RefineUninit(_, q)) => p == q,
        (TypeT::RefineValue(_, n, t, p), TypeT::RefineValue(_, m, u, q)) => {
            n == m && t == u && p == q
        }
        _ => false,
    };
    let ((xs, a), (ys, b)) = (peel(a), peel(b));
    ys.iter().all(|y| xs.iter().any(|x| same(x, y)))
        && match (&a.val, &b.val) {
            (TypeT::Pointer(x, k), TypeT::Pointer(y, l)) => {
                (k == l || *l == PointerKind::Unknown) && annotations_extend(x, y)
            }
            (TypeT::FixedArray(x, _), TypeT::FixedArray(y, _))
            | (TypeT::FlexArray(x), TypeT::FlexArray(y)) => annotations_extend(x, y),
            (TypeT::FnPtr { .. }, TypeT::FnPtr { .. }) => annotations_agree(a, b),
            _ => !has_type_annotation(b),
        }
}

/// How much of a contract a declaration states. A bare declaration states
/// none. One whose parameter or result types are annotated (`_plain`, a
/// refinement) states what the function owns, but not its specifications.
/// One with `_requires`/`_ensures` states the whole contract, its annotated
/// types included.
///
/// A redeclaration in the same file as an annotated one is annotated too:
/// clang copies a parameter's or function's annotations onto every later
/// declaration of it, a definition included, while PAL reads only the
/// specifications each declaration writes itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Contract {
    Bare,
    Types,
    Specs,
}

fn contract(decl: &FnDecl) -> Contract {
    if !decl.requires.is_empty() || !decl.ensures.is_empty() {
        Contract::Specs
    } else if decl.args.iter().any(|a| has_type_annotation(&a.ty))
        || has_type_annotation(&decl.ret_type)
    {
        Contract::Types
    } else {
        Contract::Bare
    }
}

/// The kinds of the pointers in a type, outermost first.
fn pointer_kinds(ty: &Type, out: &mut Vec<PointerKind>) {
    match &ty.val {
        TypeT::Pointer(inner, kind) => {
            out.push(kind.clone());
            pointer_kinds(inner, out);
        }
        TypeT::FixedArray(inner, _)
        | TypeT::FlexArray(inner)
        | TypeT::Plain(inner)
        | TypeT::Nullable(inner)
        | TypeT::Overread(inner)
        | TypeT::Refine(inner, _)
        | TypeT::RefineAlways(inner, _)
        | TypeT::RefineUninit(inner, _)
        | TypeT::RefineValue(inner, ..) => pointer_kinds(inner, out),
        _ => {}
    }
}

/// Whether two declarations annotate the same places of their types the same
/// way, up to the names of their parameters.
fn types_agree(earlier: &FnDecl, later: &FnDecl) -> bool {
    let renames = param_renames(earlier, later);
    let rename_type = |ty: &Rc<Type>| {
        let mut ty = (**ty).clone();
        rename_type_in_place(&mut ty, &renames);
        ty
    };
    earlier.args.len() == later.args.len()
        && earlier
            .args
            .iter()
            .zip(&later.args)
            .all(|(e, l)| annotations_agree(&rename_type(&e.ty), &l.ty))
        && annotations_agree(&rename_type(&earlier.ret_type), &later.ret_type)
}

/// Whether two declarations agree on what both of them state: their types'
/// annotations if both state at least those, and their specifications too if
/// both state them.
fn contracts_agree(earlier: &FnDecl, later: &FnDecl) -> bool {
    // Two declarations the definition adopts from are merged position by
    // position in Phase 2, which also compares their types.
    let types =
        || (earlier.adopts_signature && later.adopts_signature) || types_agree(earlier, later);
    match contract(earlier).min(contract(later)) {
        Contract::Bare => true,
        Contract::Types => types(),
        Contract::Specs => {
            let renames = param_renames(earlier, later);
            rename_specs(&earlier.requires, &renames) == later.requires
                && rename_specs(&earlier.ensures, &renames) == later.ensures
                && types()
        }
    }
}

/// Whether two spec clauses are the same up to the typedefs their types are
/// named through, and to how a zero compared with `==` is cast (`NULL` is
/// `(void *)0`).
fn same_spec(a: &Expr, b: &Expr, typedefs: &HashMap<Rc<str>, Rc<Type>>) -> bool {
    let same = |x: &Expr, y: &Expr| same_spec(x, y, typedefs);
    let same_ty = |t: &Rc<Type>, u: &Rc<Type>| {
        normalize_type(t, typedefs, &mut HashSet::new())
            == normalize_type(u, typedefs, &mut HashSet::new())
    };
    match (&a.val, &b.val) {
        (ExprT::BinOp(BinOp::Eq, a1, a2), ExprT::BinOp(BinOp::Eq, b1, b2)) => {
            let operand = |x: &Expr, y: &Expr| same(x, y) || (is_zero(x) && is_zero(y));
            operand(a1, b1) && operand(a2, b2)
        }
        (ExprT::BinOp(op, a1, a2), ExprT::BinOp(op2, b1, b2)) => {
            op == op2 && same(a1, b1) && same(a2, b2)
        }
        (ExprT::UnOp(op, x), ExprT::UnOp(op2, y)) => op == op2 && same(x, y),
        (ExprT::Cast(x, t), ExprT::Cast(y, u)) => same_ty(t, u) && same(x, y),
        (ExprT::SizeOf(t), ExprT::SizeOf(u)) => same_ty(t, u),
        _ => a == b,
    }
}

fn is_zero(e: &Expr) -> bool {
    match &e.val {
        ExprT::IntLit(n, _) => **n == num_bigint::BigInt::ZERO,
        ExprT::Cast(x, _) => is_zero(x),
        _ => false,
    }
}

fn param_renames(decl: &FnDecl, defn: &FnDecl) -> HashMap<Rc<str>, Rc<Ident>> {
    let mut renames = HashMap::new();
    for (decl_arg, defn_arg) in decl.args.iter().zip(defn.args.iter()) {
        let (Some(decl_name), Some(defn_name)) = (&decl_arg.name, &defn_arg.name) else {
            continue;
        };
        if decl_name.val != defn_name.val {
            renames.insert(decl_name.val.clone(), defn_name.clone());
        }
    }
    for (decl_arg, defn_arg) in decl.ghost_args.iter().zip(defn.ghost_args.iter()) {
        if decl_arg.name.val != defn_arg.name.val {
            renames.insert(decl_arg.name.val.clone(), defn_arg.name.clone());
        }
    }
    renames
}

fn rename_specs(exprs: &Exprs, renames: &HashMap<Rc<str>, Rc<Ident>>) -> Exprs {
    if renames.is_empty() {
        return exprs.clone();
    }
    exprs.iter().map(|e| rename_expr(e, renames)).collect()
}

fn rename_expr(expr: &Rc<Expr>, renames: &HashMap<Rc<str>, Rc<Ident>>) -> Rc<Expr> {
    let mut expr = expr.clone();
    rename_expr_in_place(Rc::make_mut(&mut expr), renames);
    expr
}

fn rename_shadowed_expr(
    binder: &Ident,
    body: &mut Rc<Expr>,
    renames: &HashMap<Rc<str>, Rc<Ident>>,
) {
    if renames.contains_key(&binder.val) {
        let mut shadowed = renames.clone();
        shadowed.remove(&binder.val);
        rename_expr_in_place(Rc::make_mut(body), &shadowed);
    } else {
        rename_expr_in_place(Rc::make_mut(body), renames);
    }
}

pub(crate) fn rename_expr_in_place(expr: &mut Expr, renames: &HashMap<Rc<str>, Rc<Ident>>) {
    match &mut expr.val {
        ExprT::Var(name) => {
            if let Some(new_name) = renames.get(&name.val) {
                *name = new_name.clone();
            }
        }
        ExprT::Deref(a)
        | ExprT::Ref(a)
        | ExprT::UnOp(_, a)
        | ExprT::Live(a)
        | ExprT::Unchanged(a)
        | ExprT::Old(a)
        | ExprT::PreIncr(a)
        | ExprT::PostIncr(a)
        | ExprT::PreDecr(a)
        | ExprT::PostDecr(a)
        | ExprT::Free(a)
        | ExprT::Member(a, _)
        | ExprT::VAttr(_, a) => rename_expr_in_place(Rc::make_mut(a), renames),
        ExprT::Index(a, b) | ExprT::BinOp(_, a, b) | ExprT::AssignExpr(a, b) => {
            rename_expr_in_place(Rc::make_mut(a), renames);
            rename_expr_in_place(Rc::make_mut(b), renames);
        }
        ExprT::ContainerOf(ptr, struct_ty, _) => {
            rename_expr_in_place(Rc::make_mut(ptr), renames);
            rename_type_in_place(Rc::make_mut(struct_ty), renames);
        }
        ExprT::Cond(a, b, c) => {
            rename_expr_in_place(Rc::make_mut(a), renames);
            rename_expr_in_place(Rc::make_mut(b), renames);
            rename_expr_in_place(Rc::make_mut(c), renames);
        }
        ExprT::FnCall(_, args) => {
            for arg in args {
                rename_expr_in_place(Rc::make_mut(arg), renames);
            }
        }
        ExprT::FnRef(_) => {}
        ExprT::FnPtrCall(f, args) => {
            rename_expr_in_place(Rc::make_mut(f), renames);
            for arg in args {
                rename_expr_in_place(Rc::make_mut(arg), renames);
            }
        }
        ExprT::Cast(a, ty) => {
            rename_expr_in_place(Rc::make_mut(a), renames);
            rename_type_in_place(Rc::make_mut(ty), renames);
        }
        ExprT::InlinePulse(code, ty) => {
            rename_inline_pulse_in_place(Rc::make_mut(code), renames);
            rename_type_in_place(Rc::make_mut(ty), renames);
        }
        ExprT::GhostSeq(code, e) => {
            rename_inline_pulse_in_place(Rc::make_mut(code), renames);
            rename_expr_in_place(Rc::make_mut(e), renames);
        }
        ExprT::Forall(binder, ty, trigs, body) | ExprT::Exists(binder, ty, trigs, body) => {
            rename_type_in_place(Rc::make_mut(ty), renames);
            for t in trigs.iter_mut().flatten() {
                rename_shadowed_expr(binder, t, renames);
            }
            rename_shadowed_expr(binder, body, renames);
        }
        ExprT::StructInit(_, fields) => {
            for (_, value) in fields {
                rename_expr_in_place(Rc::make_mut(value), renames);
            }
        }
        ExprT::UnionInit(_, _, value) => rename_expr_in_place(Rc::make_mut(value), renames),
        ExprT::ArrayInit {
            elem_ty: ty, elems, ..
        } => {
            rename_type_in_place(Rc::make_mut(ty), renames);
            for elem in elems {
                rename_expr_in_place(Rc::make_mut(elem), renames);
            }
        }
        ExprT::IntLit(_, ty)
        | ExprT::FloatLit(_, ty)
        | ExprT::Malloc(ty)
        | ExprT::Calloc(ty)
        | ExprT::SizeOf(ty)
        | ExprT::AlignOf(ty)
        | ExprT::Error(ty) => rename_type_in_place(Rc::make_mut(ty), renames),
        ExprT::MallocArray(ty, count) | ExprT::CallocArray(ty, count) => {
            rename_type_in_place(Rc::make_mut(ty), renames);
            rename_expr_in_place(Rc::make_mut(count), renames);
        }
        ExprT::MallocFlex(ty, count) | ExprT::CallocFlex(ty, count) => {
            rename_type_in_place(Rc::make_mut(ty), renames);
            rename_expr_in_place(Rc::make_mut(count), renames);
        }
        ExprT::Memset(ty, ptr, value, count) => {
            rename_type_in_place(Rc::make_mut(ty), renames);
            rename_expr_in_place(Rc::make_mut(ptr), renames);
            rename_expr_in_place(Rc::make_mut(value), renames);
            rename_expr_in_place(Rc::make_mut(count), renames);
        }
        ExprT::MemsetZero(ty, ptr) | ExprT::MemsetFill(ty, ptr, _) => {
            rename_type_in_place(Rc::make_mut(ty), renames);
            rename_expr_in_place(Rc::make_mut(ptr), renames);
        }
        ExprT::BoolLit(_) => {}
    }
}

/// `text` with the variable it is named after renamed, when raw Pulse spells
/// out one of the names generated for a variable `x`: `var_x`, `val_x`,
/// `var_x__arr` and so on (see "Annotating function arguments" in
/// `doc/pal_surface_syntax.md`).
fn rename_generated_name(text: &str, renames: &HashMap<Rc<str>, Rc<Ident>>) -> Option<Rc<str>> {
    let (prefix, rest) = text.split_once('_')?;
    if !["var", "val", "perm", "own", "loc", "inv"].contains(&prefix) {
        return None;
    }
    let (name, suffix) = match rest.strip_suffix("__arr") {
        Some(name) if !renames.contains_key(rest) => (name, "__arr"),
        _ => (rest, ""),
    };
    let new_name = &renames.get(name)?.val;
    Some(format!("{prefix}_{new_name}{suffix}").into())
}

pub(crate) fn rename_inline_pulse_in_place(
    code: &mut InlinePulseCode,
    renames: &HashMap<Rc<str>, Rc<Ident>>,
) {
    let mut qualified = false;
    for token in &mut code.tokens {
        let follows_dot = std::mem::replace(
            &mut qualified,
            matches!(token, InlinePulseToken::Verbatim(t) if t.text.val.ends_with('.')),
        );
        match token {
            InlinePulseToken::RValueAntiquot { expr, .. }
            | InlinePulseToken::LValueAntiquot { expr, .. } => {
                rename_expr_in_place(Rc::make_mut(expr), renames);
            }
            InlinePulseToken::TypeAntiquot { ty, .. }
            | InlinePulseToken::FieldAntiquot { ty, .. }
            | InlinePulseToken::AuxFnAntiquot { ty, .. }
            | InlinePulseToken::Declare { ty, .. } => {
                rename_type_in_place(Rc::make_mut(ty), renames);
            }
            InlinePulseToken::Verbatim(t) => {
                if !follows_dot && let Some(name) = rename_generated_name(&t.text.val, renames) {
                    t.text.val = name;
                }
            }
            InlinePulseToken::WitnessAntiquot(_) => {}
        }
    }
}

pub(crate) fn rename_type_in_place(ty: &mut Type, renames: &HashMap<Rc<str>, Rc<Ident>>) {
    match &mut ty.val {
        TypeT::Pointer(inner, _)
        | TypeT::FixedArray(inner, _)
        | TypeT::FlexArray(inner)
        | TypeT::Plain(inner)
        | TypeT::Nullable(inner)
        | TypeT::Overread(inner) => rename_type_in_place(Rc::make_mut(inner), renames),
        TypeT::Refine(inner, pred)
        | TypeT::RefineAlways(inner, pred)
        | TypeT::RefineUninit(inner, pred) => {
            rename_type_in_place(Rc::make_mut(inner), renames);
            rename_expr_in_place(Rc::make_mut(pred), renames);
        }
        TypeT::RefineValue(inner, binder, binder_ty, pred) => {
            rename_type_in_place(Rc::make_mut(inner), renames);
            rename_type_in_place(Rc::make_mut(binder_ty), renames);
            rename_shadowed_expr(binder, pred, renames);
        }
        TypeT::FnPtr { args, ret } => {
            for a in args {
                rename_type_in_place(Rc::make_mut(a), renames);
            }
            rename_type_in_place(Rc::make_mut(ret), renames);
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

pub fn merge(diags: &mut Diagnostics, tu: &mut TranslationUnit) {
    // Phase 1 keeps one declaration of each function, so first record what
    // Phase 2 needs of all of them: those whose signature the definition
    // adopts, and the files of those without `_requires`/`_ensures`.
    let mut adopted: HashMap<Rc<str>, Vec<FnDecl>> = HashMap::new();
    let mut unspecified_in: HashMap<Rc<str>, Vec<Rc<str>>> = HashMap::new();
    for decl in &tu.decls {
        if let DeclT::FnDecl(d) = &decl.val {
            if d.adopts_signature {
                adopted
                    .entry(d.name.val.clone())
                    .or_default()
                    .push(d.clone());
            }
            if d.requires.is_empty() && d.ensures.is_empty() {
                let file = d.name.loc.location().file_name.clone();
                unspecified_in
                    .entry(d.name.val.clone())
                    .or_default()
                    .push(file);
            }
        }
    }

    // === Phase 1: Deduplicate identical declarations from shared headers ===
    // For each declaration kind+name, keep the most complete content at the
    // earliest (first) position. This preserves the source ordering so that later
    // passes (e.g. elab) that build their environment incrementally see types
    // before they are referenced by `_include_pulse` blocks in the same file.
    {
        let mut first_idx: HashMap<(u8, Rc<str>), usize> = HashMap::new();
        let mut moves: Vec<(usize, usize)> = Vec::new();
        let mut to_remove: Vec<usize> = Vec::new();

        for (i, decl) in tu.decls.iter().enumerate() {
            // Classify by a (kind_tag, name) key
            let key: Option<(u8, Rc<str>)> = match &decl.val {
                DeclT::Typedef(td) => Some((0, td.name.val.clone())),
                DeclT::StructDefn(sd) => Some((1, sd.name.val.clone())),
                DeclT::StructDecl(name) => Some((2, name.val.clone())),
                DeclT::UnionDefn(ud) => Some((3, ud.name.val.clone())),
                DeclT::FnDefn(fd) => Some((4, fd.decl.name.val.clone())),
                DeclT::FnDecl(fd) => Some((5, fd.name.val.clone())),
                DeclT::GlobalVar(gv) => Some((6, gv.name.val.clone())),
                DeclT::IncludeDecl(inc) => Some((7, inc.module_name.clone())),
                DeclT::LetDecl(ld) => Some((8, ld.name.val.clone())),
                DeclT::OpaqueTypeDecl(td) => Some((9, td.name.val.clone())),
            };
            if let Some(key) = key {
                if let Some(&first) = first_idx.get(&key) {
                    // Merge this decl into the first position and remove the duplicate.
                    moves.push((i, first));
                    to_remove.push(i);
                } else {
                    first_idx.insert(key, i);
                }
            }
        }

        // Merge in order, comparing against the accumulated result rather than
        // the original first declaration, which may have had no specifications.
        for &(src, dst) in &moves {
            let later = tu.decls[src].clone();
            if let DeclT::FnDecl(later_decl) = &later.val
                && let DeclT::FnDecl(earlier_decl) = &tu.decls[dst].val
            {
                // The declaration stating more of the contract is kept, whichever
                // is read first: a bare redeclaration, say from a header another
                // file includes, does not replace annotated types, and neither
                // replaces `_requires`/`_ensures`. What both state must agree,
                // so annotated types are not silently replaced either.
                if !contracts_agree(earlier_decl, later_decl) {
                    report(
                        diags,
                        format!(
                            "multiple declarations of {} have differing specifications",
                            later_decl.name.val
                        ),
                        &later_decl.name.loc,
                    );
                }
                if contract(earlier_decl) > contract(later_decl) {
                    // Keep the whole signature so specs retain their parameter
                    // names, ghost binders, and annotated types.
                    continue;
                }
            }
            // A global's value, purity and externness belong to the object, not
            // to any one of its declarations, so "last wins" would discard
            // information an earlier declaration carried: in
            // `const T g = 1; const T g;` the later declaration has no
            // initializer, and a file that only sees `extern T g;` says nothing
            // about the value another file defines. Merge field-wise instead,
            // which also makes the declaration orderings agree.
            if let DeclT::GlobalVar(later_gv) = &later.val
                && let DeclT::GlobalVar(earlier_gv) = &tu.decls[dst].val
            {
                // Being an enumerator is fixed for the entity, so the two
                // declarations cannot disagree: C forbids redeclaring an
                // enumerator, and one sharing a name with a global is a
                // redeclaration clang rejects before we see it.
                debug_assert_eq!(earlier_gv.is_enum_constant, later_gv.is_enum_constant);
                let merged = GlobalVar {
                    name: later_gv.name.clone(),
                    ty: later_gv.ty.clone(),
                    init: later_gv.init.clone().or_else(|| earlier_gv.init.clone()),
                    is_pure: earlier_gv.is_pure || later_gv.is_pure,
                    // The object is external only if *no* file in this build
                    // defines it: one file seeing only an `extern` declaration
                    // does not make it external when another defines it.
                    is_extern: earlier_gv.is_extern && later_gv.is_extern,
                    opaque_to_smt: earlier_gv.opaque_to_smt || later_gv.opaque_to_smt,
                    is_enum_constant: later_gv.is_enum_constant,
                };
                // Point at whichever declaration says most about the object:
                // the one carrying the initializer, else one that defines it.
                let loc = if later_gv.init.is_some() {
                    later.loc.clone()
                } else if earlier_gv.init.is_some() || (later_gv.is_extern && !earlier_gv.is_extern)
                {
                    tu.decls[dst].loc.clone()
                } else {
                    later.loc.clone()
                };
                tu.decls[dst] = Ast {
                    loc,
                    val: DeclT::GlobalVar(merged),
                };
            } else {
                tu.decls[dst] = later;
            }
        }

        to_remove.sort_unstable();
        to_remove.dedup();
        for &i in to_remove.iter().rev() {
            tu.decls.remove(i);
        }
    }

    // === Phase 2: Merge FnDecl specs into FnDefn, remove redundant StructDecls ===
    // Build index: fn name → position of its FnDefn in tu.decls.
    // Also index StructDefns and UnionDefns by name so we can move them to the
    // position of the earliest StructDecl/declaration that referenced them.
    let mut defn_indices: HashMap<Rc<str>, usize> = HashMap::new();
    let mut struct_defn_indices: HashMap<Rc<str>, usize> = HashMap::new();
    for (i, decl) in tu.decls.iter().enumerate() {
        match &decl.val {
            DeclT::FnDefn(fn_defn) => {
                defn_indices.insert(fn_defn.decl.name.val.clone(), i);
            }
            DeclT::StructDefn(struct_defn) => {
                struct_defn_indices.insert(struct_defn.name.val.clone(), i);
            }
            _ => {}
        }
    }

    // Track which indices to remove (merged into their FnDefn/StructDefn).
    let mut to_remove: Vec<usize> = Vec::new();
    // Track moves: copy content from src to dst (applied after the analysis loop).
    let mut moves: Vec<(usize, usize)> = Vec::new();
    // Track FnDecl specs to copy into their matching FnDefn before moves/removals.
    // The trailing Vec<GhostArg> holds the declaration's ghost arguments to
    // reintroduce into a definition that declared none (see below).
    let mut spec_copies: Vec<(usize, Exprs, Exprs, Vec<GhostArg>)> = Vec::new();

    // A parameter refinement written on a declaration (`_refine` inside the
    // parameter's type) names the declaration's parameters. Under
    // `_Use_decl_annotations_` the definition inherits those types verbatim
    // while keeping its own parameter names, which C permits to differ. The
    // requires/ensures are already mapped across by `param_renames`; the
    // refinements carried in the argument types need the same treatment, or the
    // definition is checked against a predicate mentioning names it does not
    // bind.
    let mut arg_type_renames: Vec<(usize, HashMap<Rc<str>, Rc<Ident>>)> = Vec::new();
    // Parameter types and modes and the return type a definition adopts
    // (`FnDecl::adopts_signature`).
    let mut signature_copies: Vec<(usize, Vec<(Rc<Type>, ParamMode)>, Rc<Type>)> = Vec::new();
    // `_pure`, `_rec`, `_total` and `_decreases` that such declarations
    // restate: clang has checked that the definition has them too.
    let mut marker_copies: Vec<(usize, FnDecl)> = Vec::new();

    // Build an Env for type comparison (need typedef resolution)
    let mut env = Env::new();
    for decl in tu.decls.iter() {
        env.push_decl(decl);
    }

    let typedefs: HashMap<Rc<str>, Rc<Type>> = tu
        .decls
        .iter()
        .filter_map(|d| match &d.val {
            DeclT::Typedef(td) => Some((td.name.val.clone(), td.body.clone())),
            _ => None,
        })
        .collect();

    let ptr_bits = 8 * tu.pointer_size as u32;

    // Match each FnDecl to its FnDefn
    for (i, decl) in tu.decls.iter().enumerate() {
        match &decl.val {
            DeclT::FnDecl(fn_decl) => {
                if let Some(&defn_idx) = defn_indices.get(&fn_decl.name.val) {
                    let defn = match &tu.decls[defn_idx].val {
                        DeclT::FnDefn(fd) => fd,
                        _ => unreachable!(),
                    };

                    let renames = param_renames(fn_decl, &defn.decl);

                    // Validate types match. Declarations made for an alias's
                    // contract, or after the definition, instead lend it their
                    // annotated types and `_out`/`_consumes` modes: clang already
                    // checked that the C types agree. Those that lend something
                    // at one parameter must agree on it; a plain one neither
                    // objects nor erases it.
                    if !fn_decl.adopts_signature
                        && !types_match(&env, fn_decl, &defn.decl, ptr_bits)
                    {
                        report(
                            diags,
                            format!(
                                "declaration of {} has different types than its definition",
                                fn_decl.name.val
                            ),
                            &fn_decl.name.loc,
                        );
                        continue;
                    }
                    // The type a declaration states at a parameter (`None`: the
                    // result), in the definition's names, if it is annotated
                    // there. Also with its typedefs expanded, which is what
                    // decides that.
                    //
                    // Clang copies an annotation as it is written, so a
                    // declaration may also state one in the names of another.
                    // The definition's are mapped as `arg_type_renames` will.
                    let declared: Vec<HashMap<Rc<str>, Rc<Ident>>> = tu
                        .decls
                        .iter()
                        .filter_map(|d| match &d.val {
                            DeclT::FnDecl(d) if d.name.val == fn_decl.name.val => {
                                Some(param_renames(d, &defn.decl))
                            }
                            _ => None,
                        })
                        .collect();
                    let bound = |n: &Rc<str>| {
                        defn.decl
                            .args
                            .iter()
                            .any(|a| a.name.as_ref().is_some_and(|m| m.val == *n))
                            || defn.decl.ghost_args.iter().any(|g| g.name.val == *n)
                    };
                    let stated = |d: &FnDecl, at: Option<usize>| -> Option<(Type, Type)> {
                        let ty = match at {
                            Some(i) => &d.args.get(i)?.ty,
                            None => &d.ret_type,
                        };
                        let mut ty = (**ty).clone();
                        let is_defn = std::ptr::eq(d, &defn.decl);
                        if !is_defn {
                            rename_type_in_place(&mut ty, &param_renames(d, &defn.decl));
                        }
                        for renames in &declared {
                            let mut renames = renames.clone();
                            renames.retain(|n, _| is_defn || !bound(n));
                            rename_type_in_place(&mut ty, &renames);
                        }
                        let expanded =
                            normalize_type(&Rc::new(ty.clone()), &typedefs, &mut HashSet::new());
                        let mut kinds = Vec::new();
                        pointer_kinds(&expanded, &mut kinds);
                        (has_type_annotation(&expanded)
                            || kinds.iter().any(|k| *k != PointerKind::Unknown))
                        .then(|| (ty, (*expanded).clone()))
                    };
                    let same = |a: &Type, b: &Type| {
                        let (mut x, mut y) = (Vec::new(), Vec::new());
                        pointer_kinds(a, &mut x);
                        pointer_kinds(b, &mut y);
                        annotations_agree(a, b) && x == y
                    };

                    // Clang copies an annotation to a later declaration only if
                    // that has none of the same kind, so what the definition
                    // states may differ from what a declaration does. The
                    // types of a declaration after the definition are adopted
                    // below, so they must state all that the definition's do.
                    // What an earlier one states, the definition must state,
                    // or adopt.
                    let special = |m: ParamMode| matches!(m, ParamMode::Out | ParamMode::Consumed);
                    // Whether `a` states what `b` does at each place, unless
                    // `or_none` and one of them states nothing there.
                    let extends = |a: &FnDecl, b: &FnDecl, at: Option<usize>, or_none: bool| {
                        let a_ty = stated(a, at);
                        let b_ty = stated(b, at);
                        let types = match (a_ty, b_ty) {
                            (_, None) => true,
                            (None, Some(_)) => or_none,
                            (Some(a), Some(b)) => annotations_extend(&a.1, &b.1),
                        };
                        let mode = |d: &FnDecl| {
                            at.and_then(|i| Some(d.args.get(i)?.mode))
                                .filter(|m| special(*m))
                        };
                        types
                            && match (mode(a), mode(b)) {
                                (_, None) => true,
                                (None, Some(_)) => or_none,
                                (a, b) => a == b,
                            }
                    };
                    let later: &[FnDecl] =
                        adopted.get(&fn_decl.name.val).map_or(&[], |d| d.as_slice());
                    let mut places =
                        std::iter::once(None).chain((0..defn.decl.args.len()).map(Some));
                    if places.any(|at| {
                        later.iter().any(|d| !extends(d, &defn.decl, at, true))
                            || !(fn_decl.adopts_signature
                                || extends(&defn.decl, fn_decl, at, false)
                                || later.iter().any(|d| extends(d, fn_decl, at, false)))
                    }) {
                        report(
                            diags,
                            format!(
                                "declaration and definition of {} have differing specifications",
                                fn_decl.name.val
                            ),
                            &fn_decl.name.loc,
                        );
                        continue;
                    }
                    if let Some(adopted) = adopted.get(&fn_decl.name.val) {
                        // At each parameter (`None`: the result), the type
                        // that declarations lend, in the definition's names.
                        let lent = |at: Option<usize>| -> Vec<(Type, Type)> {
                            adopted.iter().filter_map(|d| stated(d, at)).collect()
                        };
                        let adopt = |at: Option<usize>, own: &Rc<Type>| {
                            let lent = lent(at);
                            let agree = lent.iter().all(|a| lent.iter().all(|b| same(&a.1, &b.1)));
                            (
                                lent.into_iter()
                                    .next()
                                    .map_or(own.clone(), |l| Rc::new(l.0)),
                                agree,
                            )
                        };
                        let (ret_type, mut agree) = adopt(None, &defn.decl.ret_type);
                        let mut args = Vec::new();
                        for (i, arg) in defn.decl.args.iter().enumerate() {
                            let modes: Vec<ParamMode> = adopted
                                .iter()
                                .filter_map(|d| d.args.get(i).map(|a| a.mode))
                                .filter(|m| matches!(m, ParamMode::Out | ParamMode::Consumed))
                                .collect();
                            let (ty, same_ty) = adopt(Some(i), &arg.ty);
                            agree &= same_ty && modes.iter().all(|m| *m == modes[0]);
                            args.push((ty, modes.first().copied().unwrap_or(arg.mode)));
                        }
                        if !agree {
                            report(
                                diags,
                                format!(
                                    "multiple declarations of {} have differing specifications",
                                    fn_decl.name.val
                                ),
                                &fn_decl.name.loc,
                            );
                        }
                        signature_copies.push((defn_idx, args, ret_type));
                        for d in adopted {
                            let renames = param_renames(d, &defn.decl);
                            let mut d = d.clone();
                            if let Some(e) = &mut d.decreases {
                                rename_expr_in_place(Rc::make_mut(e), &renames);
                            }
                            marker_copies.push((defn_idx, d));
                        }
                    }

                    if !renames.is_empty() {
                        arg_type_renames.push((defn_idx, renames.clone()));
                    }

                    let decl_has_specs =
                        !fn_decl.requires.is_empty() || !fn_decl.ensures.is_empty();
                    let defn_has_specs =
                        !defn.decl.requires.is_empty() || !defn.decl.ensures.is_empty();

                    let defn_file = &defn.decl.name.loc.location().file_name;
                    if defn_has_specs
                        && !decl_has_specs
                        && unspecified_in
                            .get(&fn_decl.name.val)
                            .is_some_and(|files| files.iter().any(|file| file != defn_file))
                    {
                        // The definition's specs are the function's, but a file
                        // translated separately may see only a declaration in
                        // another file, a header say.
                        diags.report(Diagnostic {
                            loc: defn.decl.name.loc.location().clone(),
                            level: DiagnosticLevel::Warning,
                            msg: format!(
                                "definition of {} has specifications, but its declaration does not; \
                                 callers that see only the declaration, as in a file translated \
                                 separately, are not checked against them; specifications \
                                 should be on the declaration",
                                fn_decl.name.val
                            ),
                        });
                    }

                    if decl_has_specs && defn_has_specs {
                        // Both have specs — they must match, up to
                        // declaration/definition parameter renaming and spelling.
                        let renamed_requires = rename_specs(&fn_decl.requires, &renames);
                        let renamed_ensures = rename_specs(&fn_decl.ensures, &renames);
                        let same = |a: &Exprs, b: &Exprs| {
                            a.len() == b.len()
                                && a.iter().zip(b).all(|(x, y)| same_spec(x, y, &typedefs))
                        };
                        if !same(&renamed_requires, &defn.decl.requires)
                            || !same(&renamed_ensures, &defn.decl.ensures)
                        {
                            report(
                                diags,
                                format!(
                                    "declaration and definition of {} have differing specifications",
                                    fn_decl.name.val
                                ),
                                &fn_decl.name.loc,
                            );
                            continue;
                        }
                    }

                    if decl_has_specs && !defn_has_specs {
                        // The specs we copy below (and the definition's own body)
                        // reference the declaration's ghost-argument variables. If
                        // the definition declared no ghost args of its own, the
                        // emitted `fn` signature would omit those binders and F*
                        // would reject the module with "Identifier not found:
                        // var_<ghost>". Reintroduce the declaration's ghost args in
                        // that case. When the definition declares its own ghost args
                        // they are canonical (its body is written against them and
                        // `param_renames` maps the specs onto them), so keep them;
                        // a nonzero-but-different count is a genuine inconsistency.
                        let ghost_args_to_copy = if defn.decl.ghost_args.is_empty() {
                            fn_decl.ghost_args.clone()
                        } else {
                            if fn_decl.ghost_args.len() != defn.decl.ghost_args.len() {
                                report(
                                    diags,
                                    format!(
                                        "declaration of {} lists {} ghost argument(s) but its \
                                         definition lists {}; they must match (or the definition \
                                         may omit them entirely to inherit the declaration's)",
                                        fn_decl.name.val,
                                        fn_decl.ghost_args.len(),
                                        defn.decl.ghost_args.len()
                                    ),
                                    &fn_decl.name.loc,
                                );
                            }
                            Vec::new()
                        };
                        spec_copies.push((
                            defn_idx,
                            rename_specs(&fn_decl.requires, &renames),
                            rename_specs(&fn_decl.ensures, &renames),
                            ghost_args_to_copy,
                        ));
                    }

                    // Mark FnDecl for removal — it will be merged into the FnDefn.
                    // If the forward declaration came before the definition, move
                    // the (spec-merged) definition back to the declaration's
                    // position so that other declarations between the two (e.g.
                    // _include_pulse blocks, callers) can still resolve it.
                    if i < defn_idx {
                        moves.push((defn_idx, i));
                        to_remove.push(defn_idx);
                    } else {
                        to_remove.push(i);
                    }
                }
            }
            // Remove StructDecl when a matching StructDefn exists. As with
            // functions, hoist the StructDefn to the earliest StructDecl
            // position when the decl comes first.
            DeclT::StructDecl(name) => {
                if let Some(&defn_idx) = struct_defn_indices.get(&name.val) {
                    if i < defn_idx {
                        moves.push((defn_idx, i));
                        to_remove.push(defn_idx);
                    } else {
                        to_remove.push(i);
                    }
                }
            }
            _ => {}
        }
    }

    // Map declaration parameter names onto definition parameter names inside the
    // argument types, so a `_refine` on one parameter that mentions another is
    // checked against the names the definition actually binds.
    for (defn_idx, renames) in arg_type_renames {
        if let DeclT::FnDefn(ref mut defn) = tu.decls[defn_idx].val {
            for arg in defn.decl.args.iter_mut() {
                rename_type_in_place(Rc::make_mut(&mut arg.ty), &renames);
            }
        }
    }

    for (defn_idx, d) in marker_copies {
        if let DeclT::FnDefn(ref mut defn) = tu.decls[defn_idx].val {
            defn.decl.is_pure |= d.is_pure;
            defn.decl.is_rec |= d.is_rec;
            defn.decl.is_total |= d.is_total;
            if defn.decl.decreases.is_none() {
                defn.decl.decreases = d.decreases;
            }
        }
    }

    for (defn_idx, args, ret_type) in signature_copies {
        if let DeclT::FnDefn(ref mut defn) = tu.decls[defn_idx].val {
            for (arg, (ty, mode)) in defn.decl.args.iter_mut().zip(args) {
                arg.ty = ty;
                arg.mode = mode;
            }
            defn.decl.ret_type = ret_type;
        }
    }

    // Copy specs from declarations into definitions before moving/removing them.
    for (defn_idx, requires, ensures, ghost_args) in spec_copies {
        if let DeclT::FnDefn(ref mut defn) = tu.decls[defn_idx].val {
            if defn.decl.requires.is_empty() && defn.decl.ensures.is_empty() {
                defn.decl.requires = requires;
                defn.decl.ensures = ensures;
            }
            if defn.decl.ghost_args.is_empty() && !ghost_args.is_empty() {
                defn.decl.ghost_args = ghost_args;
            }
        }
    }

    // Apply moves: copy the spec-merged FnDefn/StructDefn into the position
    // of its earliest forward declaration.
    for &(src, dst) in &moves {
        tu.decls[dst] = tu.decls[src].clone();
    }

    // Remove merged decls (iterate in reverse to preserve indices)
    to_remove.sort_unstable();
    to_remove.dedup();
    for &i in to_remove.iter().rev() {
        tu.decls.remove(i);
    }

    // === Phase 2.5: Give implicitly-declared struct tags a placeholder ===
    opaque_incomplete_unions(tu);
    declare_implicit_structs(tu);

    // === Phase 3: Order type definitions before their dependents ===
    reorder_type_deps(tu);
}

/// A key uniquely identifying a type-defining declaration. The first component
/// disambiguates the namespace (typedef / struct / union) since a typedef and a
/// struct may share the same name (e.g. `typedef struct profile profile;`).
type TypeKey = (u8, Rc<str>);

const TYPEDEF_NS: u8 = 0;
const STRUCT_NS: u8 = 1;
const UNION_NS: u8 = 2;

/// Collect the type references that appear in a type expression, descending
/// through pointers, arrays and refinements (but not into the referenced type's
/// own definition). Emission of a struct/typedef predicate recurses through
/// these layers and references each referenced type's predicate (including
/// through pointers), so the referenced type's declaration must be emitted
/// first to register its spec parameters.
///
/// `core_ref` pointers are the exception: they erase their pointee type and
/// contribute no predicate/spec at emission, so they impose no ordering
/// constraint and are deliberately not descended into (doing so would create a
/// false dependency cycle for the recursive structs core_ref exists to break).
/// Whether an annotation chain wraps a `_plain` pointer -- a bare address
/// that carries no predicate about what it points at.
fn is_plain_ptr(ty: &Type) -> bool {
    match &ty.val {
        TypeT::Plain(inner) => matches!(&inner.val, TypeT::Pointer(..)),
        TypeT::Refine(inner, _)
        | TypeT::RefineAlways(inner, _)
        | TypeT::RefineUninit(inner, _)
        | TypeT::RefineValue(inner, _, _, _)
        | TypeT::Nullable(inner)
        | TypeT::Overread(inner) => is_plain_ptr(inner),
        _ => false,
    }
}

fn collect_type_refs(ty: &Type, out: &mut Vec<TypeKey>) {
    match &ty.val {
        // See the doc comment: `core_ref` imposes no emission-order dependency.
        TypeT::Pointer(_, PointerKind::Core) => {}
        TypeT::Pointer(inner, _)
        | TypeT::FixedArray(inner, _)
        | TypeT::FlexArray(inner)
        | TypeT::Plain(inner) => collect_type_refs(inner, out),
        TypeT::Refine(inner, _)
        | TypeT::RefineAlways(inner, _)
        | TypeT::RefineUninit(inner, _)
        | TypeT::RefineValue(inner, _, _, _)
        | TypeT::Nullable(inner)
        | TypeT::Overread(inner) => collect_type_refs(inner, out),
        TypeT::TypeRef(k) => {
            let key = match k {
                TypeRefKind::Typedef(n) => (TYPEDEF_NS, n.val.clone()),
                TypeRefKind::Struct(n) => (STRUCT_NS, n.val.clone()),
                TypeRefKind::Union(n) => (UNION_NS, n.val.clone()),
            };
            out.push(key);
        }
        _ => {}
    }
}

/// By-value dependencies cannot be broken to order a pointer-reference cycle:
/// the enclosing aggregate needs their value types and byte representations.
fn collect_value_type_refs(ty: &Type, out: &mut Vec<TypeKey>) {
    match &ty.val {
        TypeT::FixedArray(inner, _)
        | TypeT::FlexArray(inner)
        | TypeT::Plain(inner)
        | TypeT::Refine(inner, _)
        | TypeT::RefineAlways(inner, _)
        | TypeT::RefineUninit(inner, _)
        | TypeT::RefineValue(inner, _, _, _)
        | TypeT::Nullable(inner)
        | TypeT::Overread(inner) => collect_value_type_refs(inner, out),
        TypeT::TypeRef(_) => collect_type_refs(ty, out),
        _ => {}
    }
}

/// Collect type references appearing anywhere in an expression (in casts,
/// allocations, `sizeof`, quantifier binders, inline-Pulse antiquotations, etc.)
/// and recursively in its subexpressions.
fn collect_refs_expr(e: &Expr, out: &mut Vec<TypeKey>) {
    match &e.val {
        ExprT::Var(_) | ExprT::BoolLit(_) => {}
        ExprT::IntLit(_, ty) | ExprT::FloatLit(_, ty) | ExprT::Error(ty) => {
            collect_type_refs(ty, out)
        }
        ExprT::Deref(a)
        | ExprT::Ref(a)
        | ExprT::UnOp(_, a)
        | ExprT::Live(a)
        | ExprT::Unchanged(a)
        | ExprT::Old(a)
        | ExprT::PreIncr(a)
        | ExprT::PostIncr(a)
        | ExprT::PreDecr(a)
        | ExprT::PostDecr(a)
        | ExprT::Free(a)
        | ExprT::Member(a, _)
        | ExprT::VAttr(_, a) => collect_refs_expr(a, out),
        ExprT::Index(a, b) | ExprT::BinOp(_, a, b) | ExprT::AssignExpr(a, b) => {
            collect_refs_expr(a, out);
            collect_refs_expr(b, out);
        }
        ExprT::ContainerOf(ptr, struct_ty, _) => {
            collect_refs_expr(ptr, out);
            collect_type_refs(struct_ty, out);
        }
        ExprT::Cond(a, b, c) => {
            collect_refs_expr(a, out);
            collect_refs_expr(b, out);
            collect_refs_expr(c, out);
        }
        ExprT::FnCall(_, args) => {
            for a in args {
                collect_refs_expr(a, out);
            }
        }
        ExprT::FnRef(_) => {}
        ExprT::FnPtrCall(f, args) => {
            collect_refs_expr(f, out);
            for a in args {
                collect_refs_expr(a, out);
            }
        }
        ExprT::Cast(a, ty) => {
            collect_refs_expr(a, out);
            collect_type_refs(ty, out);
        }
        ExprT::InlinePulse(code, ty) => {
            collect_refs_inline(code, out);
            collect_type_refs(ty, out);
        }
        ExprT::GhostSeq(code, e) => {
            collect_refs_inline(code, out);
            collect_refs_expr(e, out);
        }
        ExprT::Forall(_, ty, trigs, body) | ExprT::Exists(_, ty, trigs, body) => {
            collect_type_refs(ty, out);
            for t in trigs.iter().flatten() {
                collect_refs_expr(t, out);
            }
            collect_refs_expr(body, out);
        }
        ExprT::StructInit(_, fields) => {
            for (_, v) in fields {
                collect_refs_expr(v, out);
            }
        }
        ExprT::UnionInit(_, _, v) => collect_refs_expr(v, out),
        ExprT::ArrayInit {
            elem_ty: ty, elems, ..
        } => {
            collect_type_refs(ty, out);
            for el in elems {
                collect_refs_expr(el, out);
            }
        }
        ExprT::Malloc(ty) | ExprT::Calloc(ty) | ExprT::SizeOf(ty) | ExprT::AlignOf(ty) => {
            collect_type_refs(ty, out)
        }
        ExprT::MallocArray(ty, n) | ExprT::CallocArray(ty, n) => {
            collect_type_refs(ty, out);
            collect_refs_expr(n, out);
        }
        ExprT::MallocFlex(ty, n) | ExprT::CallocFlex(ty, n) => {
            collect_type_refs(ty, out);
            collect_refs_expr(n, out);
        }
        ExprT::Memset(ty, ptr, value, n) => {
            collect_type_refs(ty, out);
            collect_refs_expr(ptr, out);
            collect_refs_expr(value, out);
            collect_refs_expr(n, out);
        }
        ExprT::MemsetZero(ty, ptr) | ExprT::MemsetFill(ty, ptr, _) => {
            collect_type_refs(ty, out);
            collect_refs_expr(ptr, out);
        }
    }
}

/// Collect type references appearing in inline-Pulse code antiquotations.
fn collect_refs_inline(code: &InlinePulseCode, out: &mut Vec<TypeKey>) {
    for t in &code.tokens {
        match t {
            InlinePulseToken::RValueAntiquot { expr, .. }
            | InlinePulseToken::LValueAntiquot { expr, .. } => collect_refs_expr(expr, out),
            InlinePulseToken::TypeAntiquot { ty, .. }
            | InlinePulseToken::FieldAntiquot { ty, .. }
            | InlinePulseToken::AuxFnAntiquot { ty, .. }
            | InlinePulseToken::Declare { ty, .. } => collect_type_refs(ty, out),
            InlinePulseToken::Verbatim(_) | InlinePulseToken::WitnessAntiquot(_) => {}
        }
    }
}

/// Collect type references appearing in a statement and its substatements.
fn collect_refs_stmt(s: &Stmt, out: &mut Vec<TypeKey>) {
    let exprs = |es: &Exprs, out: &mut Vec<TypeKey>| {
        for e in es {
            collect_refs_expr(e, out);
        }
    };
    match &s.val {
        StmtT::Call(e) | StmtT::Assert(e) => collect_refs_expr(e, out),
        StmtT::Decl(_, ty) => collect_type_refs(ty, out),
        StmtT::Let(_, ty, value) => {
            collect_type_refs(ty, out);
            collect_refs_expr(value, out);
        }
        StmtT::DeclStackArray {
            elem_type, size, ..
        } => {
            collect_type_refs(elem_type, out);
            collect_refs_expr(size, out);
        }
        StmtT::Assign(a, b) => {
            collect_refs_expr(a, out);
            collect_refs_expr(b, out);
        }
        StmtT::If {
            cond,
            then_branch,
            else_branch,
            ensures,
        } => {
            collect_refs_expr(cond, out);
            for st in then_branch.iter() {
                collect_refs_stmt(st, out);
            }
            for st in else_branch.iter() {
                collect_refs_stmt(st, out);
            }
            exprs(ensures, out);
        }
        StmtT::Match {
            scrutinee,
            branches,
            default_branch,
            ensures,
        } => {
            collect_refs_expr(scrutinee, out);
            for branch in branches.iter() {
                exprs(&branch.patterns, out);
                for stmt in branch.body.iter() {
                    collect_refs_stmt(stmt, out);
                }
            }
            for stmt in default_branch.iter() {
                collect_refs_stmt(stmt, out);
            }
            exprs(ensures, out);
        }
        StmtT::While {
            cond,
            inv,
            requires,
            ensures,
            body,
        } => {
            collect_refs_expr(cond, out);
            exprs(inv, out);
            exprs(requires, out);
            exprs(ensures, out);
            for st in body.iter() {
                collect_refs_stmt(st, out);
            }
        }
        StmtT::Return(Some(e)) => collect_refs_expr(e, out),
        StmtT::GhostStmt(code) => collect_refs_inline(code, out),
        StmtT::Label { ensures, .. } => exprs(ensures, out),
        StmtT::GotoBlock { body, ensures, .. } => {
            for st in body.iter() {
                collect_refs_stmt(st, out);
            }
            exprs(ensures, out);
        }
        StmtT::Return(None)
        | StmtT::Break
        | StmtT::Continue
        | StmtT::Goto(_)
        | StmtT::ScopeEnd(_)
        | StmtT::Error => {}
    }
}
fn in_dependency_cycle(node: usize, prereqs: &[Vec<usize>], done: &[bool]) -> bool {
    let mut seen = vec![false; prereqs.len()];
    let mut pending = prereqs[node].clone();
    while let Some(i) = pending.pop() {
        if i == node {
            return true;
        }
        if !done[i] && !seen[i] {
            seen[i] = true;
            pending.extend(&prereqs[i]);
        }
    }
    false
}

/// Emit each declaration after the types it references by-value or by-pointer.
///
/// This is required because emission populates the spec-parameter tables for a
/// type when its predicate is emitted, and a dependent type's predicate reads
/// those tables. Earlier merge phases can hoist a struct definition to the
/// position of an earlier forward declaration (e.g. introduced by a forward
/// `typedef`), which would otherwise place a struct before an anonymous struct
/// lifted out of one of its fields.
fn reorder_type_deps(tu: &mut TranslationUnit) {
    let n = tu.decls.len();
    if n == 0 {
        return;
    }

    // Map each type-defining declaration to its key.
    let mut node_of_key: HashMap<TypeKey, usize> = HashMap::new();
    for (i, d) in tu.decls.iter().enumerate() {
        let key = match &d.val {
            DeclT::Typedef(t) => Some((TYPEDEF_NS, t.name.val.clone())),
            DeclT::StructDefn(s) => Some((STRUCT_NS, s.name.val.clone())),
            DeclT::UnionDefn(u) => Some((UNION_NS, u.name.val.clone())),
            _ => None,
        };
        if let Some(key) = key {
            node_of_key.insert(key, i);
        }
    }

    // Compute prerequisites: indices that must precede each declaration.
    let mut prereqs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut value_prereqs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, d) in tu.decls.iter().enumerate() {
        let mut refs: Vec<TypeKey> = Vec::new();
        collect_decl_type_refs(d, true, &mut refs);
        for r in refs {
            if let Some(&j) = node_of_key.get(&r) {
                if j != i {
                    prereqs[i].push(j);
                }
            }
        }
        let mut refs = Vec::new();
        match &d.val {
            DeclT::Typedef(t) => collect_value_type_refs(&t.body, &mut refs),
            DeclT::StructDefn(s) => {
                collect_value_type_refs(&s.refines, &mut refs);
                for f in &s.fields {
                    collect_value_type_refs(&f.val.logical_type(&f.loc), &mut refs);
                }
            }
            DeclT::UnionDefn(u) => {
                for f in &u.fields {
                    collect_value_type_refs(&f.val.logical_type(&f.loc), &mut refs);
                }
            }
            _ => {
                value_prereqs[i] = prereqs[i].clone();
                continue;
            }
        }
        for r in refs {
            if let Some(&j) = node_of_key.get(&r)
                && j != i
            {
                value_prereqs[i].push(j);
            }
        }
    }

    // Stable topological sort: repeatedly pick the lowest-indexed declaration
    // whose prerequisites are already placed. Break pointer cycles only after
    // satisfying by-value dependencies, and only at a node on the cycle:
    // unrelated owners of that node must still wait for its representation.
    // Keep a final source-order fallback for malformed cycles.
    let mut done = vec![false; n];
    let mut order: Vec<usize> = Vec::with_capacity(n);
    while order.len() < n {
        let picked = (0..n)
            .find(|&i| !done[i] && prereqs[i].iter().all(|&j| done[j]))
            .or_else(|| {
                (0..n).find(|&i| {
                    !done[i]
                        && value_prereqs[i].iter().all(|&j| done[j])
                        && in_dependency_cycle(i, &prereqs, &done)
                })
            })
            .or_else(|| (0..n).find(|&i| !done[i]))
            .expect("at least one undone declaration");
        done[picked] = true;
        order.push(picked);
    }

    if order.iter().enumerate().any(|(pos, &i)| pos != i) {
        let mut old: Vec<Option<_>> = std::mem::take(&mut tu.decls)
            .into_iter()
            .map(Some)
            .collect();
        tu.decls = order.into_iter().map(|i| old[i].take().unwrap()).collect();
    }
}

/// Synthesize a `StructDecl` for every struct tag that is referenced but never
/// declared or defined in this translation unit.
///
/// C lets a struct tag be introduced implicitly by its first use, so
///
/// ```c
/// struct holder { struct opaque *p; };   // no `struct opaque;` anywhere
/// ```
///
/// names a perfectly legal incomplete type. Clang only hands us a `RecordDecl`
/// for a tag that appears in declaration position, so the implicit case
/// produced no `StructDecl`, and `check` reported `unknown struct opaque`.
///
/// That diagnostic did not stop emission: `Struct_holder.fst` was still written
/// out referring to `Struct_opaque.struct_opaque`, a module that was never
/// created. Every consumer then failed with `Error 72: Module name
/// Struct_opaque could not be resolved` -- which reads like a proof failure and
/// is nothing of the kind. Real SDK headers often declare such pointer
/// fields to a struct that is never declared anywhere else.
///
/// The treatment here is exactly the one an explicit `struct opaque;` already
/// receives: an axiomatized placeholder module. An incomplete type cannot be
/// used by value in C, so nothing is lost by having no layout for it, and
/// making the implicit and explicit spellings agree is the whole of the fix.
///
/// Synthesized declarations go at the FRONT of the unit, before any use.
/// `reorder_type_deps` runs afterwards and is free to move them.
fn declare_implicit_structs(tu: &mut TranslationUnit) {
    let mut known: HashSet<Rc<str>> = HashSet::new();
    for decl in &tu.decls {
        match &decl.val {
            DeclT::StructDefn(d) => {
                known.insert(d.name.val.clone());
            }
            DeclT::StructDecl(n) => {
                known.insert(n.val.clone());
            }
            _ => {}
        }
    }

    // `collect_type_refs` deliberately does not descend into `core_ref`
    // pointers, which is right here too: a `core_ref` erases its pointee on
    // emission, so it never names the module and needs no placeholder.
    let mut refs: Vec<TypeKey> = Vec::new();
    for decl in &tu.decls {
        collect_decl_type_refs(decl, false, &mut refs);
    }

    let mut missing: Vec<Rc<str>> = Vec::new();
    let mut seen: HashSet<Rc<str>> = HashSet::new();
    for (ns, name) in refs {
        if ns == STRUCT_NS && !known.contains(&name) && seen.insert(name.clone()) {
            missing.push(name);
        }
    }

    // Deterministic order: two runs over the same input must emit the same
    // modules in the same order, or the per-image merge in a driver that
    // compares outputs byte-for-byte will see spurious disagreements.
    missing.sort();

    // A unit with no declarations cannot reference a struct, so `missing` is
    // empty here and the loop does not run.
    let Some(loc) = tu.decls.first().map(|d| d.loc.clone()) else {
        return;
    };

    for name in missing.into_iter().rev() {
        let ident = Rc::new(Ast {
            val: name,
            loc: loc.clone(),
        });
        tu.decls.insert(
            0,
            Ast {
                loc: loc.clone(),
                val: DeclT::StructDecl(ident),
            },
        );
    }
}

/// Turn every union tag the unit names but never defines into a struct tag.
///
/// A header can name `union u` only through pointers in a unit that never
/// sees its body -- a forward-declared request type, say. Such a tag has no
/// size and no members, just like an incomplete struct, and C's single tag
/// namespace means no struct shares its name. Respelling it as a struct gives
/// it the opaque placeholder `declare_implicit_structs` already provides,
/// instead of a reference to a union module that is never created.
fn opaque_incomplete_unions(tu: &mut TranslationUnit) {
    let defined: HashSet<Rc<str>> = tu
        .decls
        .iter()
        .filter_map(|d| match &d.val {
            DeclT::UnionDefn(u) => Some(u.name.val.clone()),
            _ => None,
        })
        .collect();
    let mut refs: Vec<TypeKey> = Vec::new();
    for decl in &tu.decls {
        collect_decl_type_refs(decl, false, &mut refs);
    }
    let missing: HashSet<Rc<str>> = refs
        .into_iter()
        .filter(|(ns, name)| *ns == UNION_NS && !defined.contains(name))
        .map(|(_, name)| name)
        .collect();
    if !missing.is_empty() {
        crate::pass::elim_cis::rewrite_union_refs_to_struct(tu, &missing);
    }
}

/// Collect every type a declaration mentions: its own types, the types in its
/// specification clauses, and (for a definition) the types in its body.
///
/// Extracted so `reorder_type_deps` and `declare_implicit_structs` cannot drift
/// apart. They ask the same question -- which types does this declaration name
/// -- and a tag missed here becomes a dangling module reference in one pass or
/// a bad emission order in the other.
fn collect_decl_type_refs(d: &Decl, skip_plain_ptrs: bool, refs: &mut Vec<TypeKey>) {
    match &d.val {
        DeclT::Typedef(t) => collect_type_refs(&t.body, refs),
        DeclT::StructDefn(s) => {
            collect_type_refs(&s.refines, refs);
            for f in &s.fields {
                let fty = f.val.logical_type(&f.loc);
                // A pointer field's F* type is `ptr`, so the only reason a
                // struct has to follow the one it points at is the ownership
                // predicate -- and a `_plain` pointer has none. Dropping the
                // edge is what lets a pair of mutually referential structs be
                // emitted at all.
                if skip_plain_ptrs && is_plain_ptr(&fty) {
                    continue;
                }
                collect_type_refs(&fty, refs);
            }
        }
        DeclT::UnionDefn(u) => {
            for f in &u.fields {
                collect_type_refs(&f.val.logical_type(&f.loc), refs);
            }
        }
        // Functions, globals and let-definitions also reference type
        // predicates (via their signature types) when emitting specs, so
        // they must follow the type definitions they mention.
        DeclT::FnDecl(fd) => {
            collect_type_refs(&fd.ret_type, refs);
            for a in &fd.args {
                collect_type_refs(&a.ty, refs);
            }
            for e in fd.requires.iter().chain(fd.ensures.iter()) {
                collect_refs_expr(e, refs);
            }
        }
        DeclT::FnDefn(fd) => {
            collect_type_refs(&fd.decl.ret_type, refs);
            for a in &fd.decl.args {
                collect_type_refs(&a.ty, refs);
            }
            for e in fd.decl.requires.iter().chain(fd.decl.ensures.iter()) {
                collect_refs_expr(e, refs);
            }
            for st in fd.body.iter() {
                collect_refs_stmt(st, refs);
            }
        }
        DeclT::LetDecl(ld) => {
            collect_type_refs(&ld.ret_type, refs);
            for a in &ld.params {
                collect_type_refs(&a.ty, refs);
            }
            for e in ld.requires.iter().chain(ld.ensures.iter()) {
                collect_refs_expr(e, refs);
            }
            collect_refs_expr(&ld.body, refs);
        }
        DeclT::GlobalVar(gv) => collect_type_refs(&gv.ty, refs),
        _ => {}
    }
}
