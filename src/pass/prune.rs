use std::{
    collections::{HashMap, HashSet},
    hash::Hash,
    rc::Rc,
};

use crate::ir::*;

struct Deps<T> {
    roots: HashSet<T>,
    deps: HashMap<T, HashSet<T>>,
}

impl<T: Eq + Hash> Deps<T> {
    fn new() -> Deps<T> {
        Deps {
            roots: HashSet::new(),
            deps: HashMap::new(),
        }
    }

    fn add_root(&mut self, root: T) {
        self.roots.insert(root);
    }

    fn deps_for(&mut self, from: T) -> &mut HashSet<T> {
        self.deps.entry(from).or_default()
    }

    fn propagate(&mut self) -> PropagatedDeps<'_, T> {
        let mut todo = vec![];
        for r in &self.roots {
            if let Some(t) = self.deps.remove(r) {
                todo.push(t);
            }
        }
        while let Some(next) = todo.pop() {
            for n in next {
                if let Some(t) = self.deps.remove(&n) {
                    todo.push(t);
                }
                self.roots.insert(n);
            }
        }
        PropagatedDeps(self)
    }
}

struct PropagatedDeps<'a, T>(&'a Deps<T>);
impl<'a, T: Eq + Hash> PropagatedDeps<'a, T> {
    #[inline]
    fn contains(&self, t: &T) -> bool {
        self.0.roots.contains(t)
    }
}

#[derive(Debug, Hash, PartialEq, Eq, Clone)]
enum DeclName {
    Fn(Rc<str>),
    Struct(Rc<str>),
    Union(Rc<str>),
    Typedef(Rc<str>),
    GlobalVar(Rc<str>),
    Include(Rc<str>),
    /// Not a declaration: the F* module an `_include_pulse(M, ...)` block
    /// contributes to, reached by a verbatim `M.x` in inline Pulse and
    /// leading to every block of that module. Without it, a block in a header
    /// is dropped however much main-file code names it, because verbatim F*
    /// otherwise contributes no dependency at all.
    IncludeModule(Rc<str>),
}

fn in_main_file(main_files: &[Rc<str>], loc: &SourceInfo) -> bool {
    main_files.iter().any(|mf| loc.location().file_name == *mf)
}

fn scan_field(deps: &mut HashSet<DeclName>, field: &Field) {
    match &field.val {
        FieldT::Plain { name: _, ty } => scan_type(deps, ty),
        FieldT::BitField { name: _, ty, .. } => scan_type(deps, ty),
    }
}

fn scan_type(deps: &mut HashSet<DeclName>, ty: &Type) {
    match &ty.val {
        TypeT::Int {
            signed: _,
            width: _,
        } => {}
        TypeT::Float { width: _ } => {}
        TypeT::SizeT => {}
        TypeT::PtrdiffT => {}
        TypeT::Pointer(to, kind) => {
            scan_type(deps, &*to);
            match kind {
                PointerKind::Unknown => {}
                PointerKind::Ref => {}
                PointerKind::Array => {}
                PointerKind::ArrayPtr => {}
                PointerKind::Core => {}
            }
        }
        TypeT::FixedArray(elem_ty, _) => {
            scan_type(deps, elem_ty);
        }
        TypeT::FlexArray(elem_ty) => {
            scan_type(deps, elem_ty);
        }
        TypeT::FnPtr { args, ret, .. } => {
            for a in args {
                scan_type(deps, a);
            }
            scan_type(deps, ret);
        }
        TypeT::Unknown => {}
        TypeT::Error => {}
        TypeT::Void => {}
        TypeT::SLProp => {}
        TypeT::Bool => {}
        TypeT::TypeRef(n) => {
            deps.insert(match n {
                TypeRefKind::Typedef(n) => DeclName::Typedef(n.val.clone()),
                TypeRefKind::Struct(n) => DeclName::Struct(n.val.clone()),
                TypeRefKind::Union(n) => DeclName::Union(n.val.clone()),
            });
        }
        TypeT::Refine(ty, p) | TypeT::RefineAlways(ty, p) | TypeT::RefineUninit(ty, p) => {
            scan_type(deps, ty);
            scan_expr(deps, p);
        }
        TypeT::RefineValue(ty, _binding_name, binding_ty, p) => {
            scan_type(deps, ty);
            scan_type(deps, binding_ty);
            scan_expr(deps, p);
        }
        TypeT::Plain(ty) => scan_type(deps, ty),
        TypeT::Nullable(ty) | TypeT::Overread(ty) => scan_type(deps, ty),
        TypeT::SpecInt | TypeT::SpecNat => {}
    }
}

// A generated module referenced from verbatim inline-Pulse text is a real dependency, but the
// text is opaque to the scanner. Recover the referenced declaration from the module name, which
// `emit::module_name_for_decl` builds by prefixing the C name.
fn scan_verbatim_module_ref(deps: &mut HashSet<DeclName>, text: &str) {
    for segment in text.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        for (prefix, wrap) in [
            ("Func_", (|n| DeclName::Fn(n)) as fn(Rc<str>) -> DeclName),
            ("Global_", |n| DeclName::GlobalVar(n)),
            ("Typedef_", |n| DeclName::Typedef(n)),
            ("Struct_", |n| DeclName::Struct(n)),
            ("Union_", |n| DeclName::Union(n)),
        ] {
            if let Some(name) = segment.strip_prefix(prefix) {
                if !name.is_empty() {
                    deps.insert(wrap(Rc::from(name)));
                }
            }
        }
        // An INCLUDES module is referred to by its bare name, with no prefix to
        // recognize it by, so every segment has to be offered as a candidate. A
        // segment that names no module simply matches no declaration.
        if !segment.is_empty() {
            deps.insert(DeclName::Include(Rc::from(segment)));
        }
    }
}

fn scan_inline_pulse_code(deps: &mut HashSet<DeclName>, code: &InlinePulseCode) {
    for tok in &code.tokens {
        match tok {
            InlinePulseToken::RValueAntiquot { expr, .. }
            | InlinePulseToken::LValueAntiquot { expr, .. } => scan_expr(deps, expr),
            InlinePulseToken::TypeAntiquot { ty, .. } | InlinePulseToken::Declare { ty, .. } => {
                scan_type(deps, ty)
            }
            InlinePulseToken::Verbatim(tok) => {
                scan_verbatim_module_ref(deps, &tok.text.val);
                // Any capitalized identifier may be a module qualifier; the
                // node is inert unless an `_include_pulse` defines it.
                if tok.text.val.starts_with(|c: char| c.is_ascii_uppercase()) {
                    deps.insert(DeclName::IncludeModule(tok.text.val.clone()));
                }
            }
            InlinePulseToken::WitnessAntiquot(_) => {}
            InlinePulseToken::FieldAntiquot { ty, .. } => {
                scan_type(deps, ty);
            }
            InlinePulseToken::AuxFnAntiquot { ty, .. } => {
                scan_type(deps, ty);
            }
        }
    }
}

fn scan_expr(deps: &mut HashSet<DeclName>, rv: &Expr) {
    match &rv.val {
        // Keeps a global of this name alive: without this edge a global
        // declared in a header is unreachable from the main-file roots and
        // gets pruned, leaving `&g` with no addressable global to emit.
        //
        // Prune runs before elab, so a `Var` carries no scope information and
        // a local cannot be told apart from a global. The edge is therefore
        // unconditional; it can only over-retain, never under-retain.
        ExprT::Var(n) => {
            deps.insert(DeclName::GlobalVar(n.val.clone()));
        }
        ExprT::Deref(v) => scan_expr(deps, v),
        ExprT::Member(x, _a) => scan_expr(deps, x),
        ExprT::VAttr(_, x) => scan_expr(deps, x),
        ExprT::Index(arr, idx) => {
            scan_expr(deps, arr);
            scan_expr(deps, idx);
        }
        ExprT::IntLit(_, ty) | ExprT::FloatLit(_, ty) => scan_type(deps, ty),
        ExprT::Ref(v) => scan_expr(deps, v),
        ExprT::Cast(val, ty) => {
            scan_expr(deps, val);
            scan_type(deps, ty);
        }
        ExprT::Error(ty) => scan_type(deps, ty),
        ExprT::SizeOf(ty) | ExprT::AlignOf(ty) => scan_type(deps, ty),
        ExprT::Malloc(ty) | ExprT::Calloc(ty) => scan_type(deps, ty),
        ExprT::MallocArray(ty, count) | ExprT::CallocArray(ty, count) => {
            scan_type(deps, ty);
            scan_expr(deps, count);
        }
        ExprT::MallocFlex(ty, count) | ExprT::CallocFlex(ty, count) => {
            scan_type(deps, ty);
            scan_expr(deps, count);
        }
        ExprT::Memset(ty, ptr, value, count) => {
            scan_type(deps, ty);
            scan_expr(deps, ptr);
            scan_expr(deps, value);
            scan_expr(deps, count);
        }
        ExprT::MemsetZero(ty, ptr) | ExprT::MemsetFill(ty, ptr, _) => {
            scan_type(deps, ty);
            scan_expr(deps, ptr);
        }
        ExprT::Free(val) => scan_expr(deps, val),
        ExprT::ContainerOf(ptr, struct_ty, _) => {
            scan_expr(deps, ptr);
            scan_type(deps, struct_ty);
        }
        ExprT::PreIncr(val) | ExprT::PostIncr(val) | ExprT::PreDecr(val) | ExprT::PostDecr(val) => {
            scan_expr(deps, val)
        }
        ExprT::InlinePulse(code, ty) => {
            scan_type(deps, ty);
            scan_inline_pulse_code(deps, code);
        }
        ExprT::GhostSeq(code, val) => {
            scan_inline_pulse_code(deps, code);
            scan_expr(deps, val);
        }
        ExprT::UnOp(_, arg) => scan_expr(deps, arg),
        ExprT::BinOp(_, lhs, rhs) => {
            scan_expr(deps, lhs);
            scan_expr(deps, rhs);
        }
        ExprT::FnCall(f, args) => {
            deps.insert(DeclName::Fn(f.val.clone()));
            scan_exprs(deps, args);
        }
        ExprT::FnRef(f) => {
            deps.insert(DeclName::Fn(f.val.clone()));
        }
        ExprT::FnPtrCall(f, args) => {
            scan_expr(deps, f);
            scan_exprs(deps, args);
        }
        ExprT::BoolLit(_) => {}
        ExprT::Live(v) | ExprT::Unchanged(v) => scan_expr(deps, v),
        ExprT::Old(v) => scan_expr(deps, v),
        ExprT::Forall(_, ty, trigs, body) | ExprT::Exists(_, ty, trigs, body) => {
            scan_type(deps, ty);
            for t in trigs.iter().flatten() {
                scan_expr(deps, t);
            }
            scan_expr(deps, body);
        }
        ExprT::StructInit(name, fields) => {
            deps.insert(DeclName::Struct(name.val.clone()));
            for (_fld_name, fld_val) in fields {
                scan_expr(deps, fld_val);
            }
        }
        ExprT::UnionInit(name, _, fld_val) => {
            deps.insert(DeclName::Union(name.val.clone()));
            scan_expr(deps, fld_val);
        }
        ExprT::ArrayInit { elem_ty, elems, .. } => {
            scan_type(deps, elem_ty);
            for elem in elems {
                scan_expr(deps, elem);
            }
        }
        ExprT::Cond(cond, then_expr, else_expr) => {
            scan_expr(deps, cond);
            scan_expr(deps, then_expr);
            scan_expr(deps, else_expr);
        }
        ExprT::AssignExpr(lhs, rhs) => {
            scan_expr(deps, lhs);
            scan_expr(deps, rhs);
        }
    }
}

fn scan_exprs(deps: &mut HashSet<DeclName>, rvs: &Exprs) {
    for rv in rvs {
        scan_expr(deps, rv);
    }
}

fn scan_stmt(deps: &mut HashSet<DeclName>, stmt: &Stmt) {
    match &stmt.val {
        StmtT::Call(v) => scan_expr(deps, v),
        StmtT::Decl(_name, ty) => scan_type(deps, ty),
        StmtT::Let(_name, ty, value) => {
            scan_type(deps, ty);
            scan_expr(deps, value);
        }
        StmtT::DeclStackArray {
            elem_type, size, ..
        } => {
            scan_type(deps, elem_type);
            scan_expr(deps, size);
        }
        StmtT::Assign(lhs, v) => {
            scan_expr(deps, lhs);
            scan_expr(deps, v);
        }
        StmtT::If {
            cond,
            then_branch,
            else_branch,
            ensures,
        } => {
            scan_expr(deps, cond);
            scan_exprs(deps, ensures);
            scan_stmts(deps, then_branch);
            scan_stmts(deps, else_branch)
        }
        StmtT::Match {
            scrutinee,
            branches,
            default_branch,
            ensures,
        } => {
            scan_expr(deps, scrutinee);
            for branch in &**branches {
                scan_exprs(deps, &branch.patterns);
                scan_stmts(deps, &branch.body);
            }
            scan_stmts(deps, default_branch);
            scan_exprs(deps, ensures);
        }
        StmtT::While {
            cond,
            inv,
            requires,
            ensures,
            body,
        } => {
            scan_expr(deps, cond);
            scan_exprs(deps, inv);
            scan_exprs(deps, requires);
            scan_exprs(deps, ensures);
            scan_stmts(deps, body);
        }
        StmtT::Break | StmtT::Continue => {}
        StmtT::Return(v) => {
            if let Some(v) = v {
                scan_expr(deps, v)
            }
        }
        StmtT::Assert(v) => scan_expr(deps, v),
        StmtT::GhostStmt(code) => scan_inline_pulse_code(deps, code),
        StmtT::Goto(_) | StmtT::ScopeEnd(_) => {}
        StmtT::Label { ensures, .. } => {
            for e in &**ensures {
                scan_expr(deps, e)
            }
        }
        StmtT::GotoBlock {
            body,
            label: _,
            ensures,
        } => {
            scan_stmts(deps, body);
            for e in &**ensures {
                scan_expr(deps, e)
            }
        }
        StmtT::Error => {}
    }
}

fn scan_stmts(deps: &mut HashSet<DeclName>, stmts: &Vec<Rc<Stmt>>) {
    for stmt in stmts {
        scan_stmt(deps, stmt);
    }
}

fn decl_name(decl: &Decl) -> DeclName {
    match &decl.val {
        DeclT::FnDefn(fn_defn) => DeclName::Fn(fn_defn.decl.name.val.clone()),
        DeclT::FnDecl(fn_decl) => DeclName::Fn(fn_decl.name.val.clone()),
        DeclT::Typedef(type_defn) => DeclName::Typedef(type_defn.name.val.clone()),
        DeclT::StructDefn(struct_defn) => DeclName::Struct(struct_defn.name.val.clone()),
        DeclT::StructDecl(name) => DeclName::Struct(name.val.clone()),
        DeclT::UnionDefn(union_defn) => DeclName::Union(union_defn.name.val.clone()),
        DeclT::IncludeDecl(include_decl) => DeclName::Include(include_decl.module_name.clone()),
        DeclT::LetDecl(let_decl) => DeclName::Fn(let_decl.name.val.clone()),
        DeclT::OpaqueTypeDecl(decl) => DeclName::Typedef(decl.name.val.clone()),
        DeclT::GlobalVar(gv) => DeclName::GlobalVar(gv.name.val.clone()),
    }
}

/// The struct a `_plain` typedef names, if `ty` is one's body.
fn plain_struct_name(ty: &Type) -> Option<Rc<str>> {
    fn go(ty: &Type, plain: bool) -> Option<Rc<str>> {
        match &ty.val {
            TypeT::Plain(t) => go(t, true),
            TypeT::Refine(t, _)
            | TypeT::RefineAlways(t, _)
            | TypeT::RefineUninit(t, _)
            | TypeT::RefineValue(t, ..)
            | TypeT::Nullable(t) => go(t, plain),
            TypeT::TypeRef(TypeRefKind::Struct(n)) if plain => Some(n.val.clone()),
            _ => None,
        }
    }
    go(ty, false)
}

fn scan_translation_unit(deps: &mut Deps<DeclName>, tu: &TranslationUnit) {
    fn scan_fn_decl(
        ds: &mut HashSet<DeclName>,
        FnDecl {
            name: _,
            ret_type,
            args,
            ghost_args,
            requires,
            ensures,
            is_pure: _,
            is_rec: _,
            is_total: _,
            adopts_signature: _,
            decreases: _,
        }: &FnDecl,
    ) {
        for ga in ghost_args {
            scan_type(ds, &ga.ty);
        }
        for arg in args {
            scan_type(ds, &arg.ty)
        }
        scan_type(ds, &ret_type);

        for r in requires {
            scan_expr(ds, r);
        }
        for e in ensures {
            scan_expr(ds, e);
        }
    }

    for decl in &tu.decls {
        let n = decl_name(decl);
        match &decl.val {
            DeclT::FnDefn(FnDefn { decl, body }) => {
                let ds = deps.deps_for(n);
                scan_fn_decl(ds, &decl);
                scan_stmts(ds, &body);
            }
            DeclT::FnDecl(fn_decl) => {
                scan_fn_decl(deps.deps_for(n), fn_decl);
            }
            DeclT::Typedef(TypeDefn {
                name: _,
                body,
                is_pointer_view: _,
            }) => {
                // A `_plain` typedef of a struct makes the struct plain
                // (emit_palow's plain_structs) wherever the struct is used,
                // though nothing need name the typedef: keep it with the
                // struct, or one in a header is pruned and the struct gets
                // its ownership back.
                if let Some(s) = plain_struct_name(body) {
                    deps.deps_for(DeclName::Struct(s)).insert(n.clone());
                }
                scan_type(deps.deps_for(n), body)
            }
            DeclT::StructDefn(StructDefn {
                name: _,
                refines,
                fields,
                eager_unfold_pred: _,
                const_pointees: _,
                owning: _,
            }) => {
                let ds = deps.deps_for(n);
                scan_type(ds, refines);
                for f in fields {
                    scan_field(ds, f);
                }
            }
            DeclT::StructDecl(_) => {
                deps.deps_for(n);
            }
            DeclT::UnionDefn(UnionDefn { fields, .. }) => {
                let ds = deps.deps_for(n);
                for f in fields {
                    scan_field(ds, f);
                }
            }
            DeclT::IncludeDecl(code) => {
                let ds = deps.deps_for(n.clone());
                scan_inline_pulse_code(ds, &code.code);
                deps.deps_for(DeclName::IncludeModule(code.module_name.clone()))
                    .insert(n);
            }
            DeclT::LetDecl(let_decl) => {
                let ds = deps.deps_for(n);
                scan_type(ds, &let_decl.ret_type);
                for arg in &let_decl.params {
                    scan_type(ds, &arg.ty);
                }
                scan_exprs(ds, &let_decl.requires);
                scan_exprs(ds, &let_decl.ensures);
                scan_expr(ds, &let_decl.body);
            }
            DeclT::OpaqueTypeDecl(decl) => {
                let ds = deps.deps_for(n);
                scan_inline_pulse_code(ds, &decl.code);
            }
            DeclT::GlobalVar(GlobalVar {
                name: _,
                ty,
                init,
                is_pure: _,
                is_extern: _,
                opaque_to_smt: _,
                is_enum_constant: _,
            }) => {
                let ds = deps.deps_for(n);
                scan_type(ds, ty);
                if let Some(init) = init {
                    scan_expr(ds, init);
                }
            }
        }
    }
}

/// Keep the declarations of the main files, the `required_functions`, and
/// what they use. `selected_units`, if given, holds the TU-local name prefixes
/// of the units the selection applies to (`--only-function-in`): a selected
/// TU-local function of another unit is kept only if something uses it.
pub fn prune(
    tu: &mut TranslationUnit,
    required_functions: &[String],
    selected_units: Option<&HashSet<String>>,
) {
    let mut deps = Deps::new();
    scan_translation_unit(&mut deps, tu);
    for name in required_functions {
        deps.add_root(DeclName::Fn(Rc::from(name.as_str())));
    }
    // A selected TU-local function is known by its renamed name.
    for decl in &tu.decls {
        if let DeclT::FnDefn(f) = &decl.val
            && let name = &*f.decl.name.val
            && let source = crate::pass::linkage::source_name(name)
            && required_functions.iter().any(|n| n == source)
            && (source.len() == name.len()
                || selected_units.is_none_or(|units| {
                    units.iter().any(|prefix| name.starts_with(prefix.as_str()))
                }))
        {
            deps.add_root(decl_name(decl));
        }
    }
    for decl in &tu.decls {
        if in_main_file(&tu.main_file_names, &decl.loc) {
            deps.add_root(decl_name(&decl))
        }
    }
    let deps = deps.propagate();
    tu.decls.retain(|decl| deps.contains(&decl_name(decl)));
}
