//! Addresses handed to code PAL knows nothing about in a form that says
//! nothing of the object they are of: as an integer, or as a pointer to
//! storage of no type or of an incomplete type. The specification of a
//! function with no body and no contract does not mention such an object, so a
//! caller that knows what it holds must not assume it unchanged.

use super::*;

/// The forms of a value that matter here.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Form {
    Int,
    /// A pointer to `void` or to an incomplete type.
    Opaque,
    /// Any other pointer to storage.
    Object,
    Aggregate,
    Other,
}

/// What a value may be the address of.
#[derive(Default)]
pub(super) struct Origin {
    /// An object of a known type, or what a `void *` from outside the function
    /// points at.
    pub known: bool,
    /// What these parameters were given.
    pub params: HashSet<String>,
}

/// What one function stores where, without regard to order.
pub(super) struct Flow<'a> {
    pub(super) tds: &'a Typedefs<'a>,
    env: Env,
    params: HashSet<String>,
    locals: HashSet<String>,
    /// The values stored in each variable, or in or through a part of it.
    stores: HashMap<String, Vec<Rc<Expr>>>,
}

type Seen = HashSet<(String, Form)>;

/// The variable that the storage `e` names or points at is reached from.
fn root(e: &Expr) -> Option<String> {
    match &strip_vattr(e).val {
        ExprT::Var(v) => Some(v.val.to_string()),
        ExprT::Member(x, _)
        | ExprT::Index(x, _)
        | ExprT::Deref(x)
        | ExprT::Ref(x)
        | ExprT::Cast(x, _)
        | ExprT::BinOp(BinOp::Add | BinOp::Sub, x, _) => root(x),
        _ => None,
    }
}

fn declare(ss: &Stmts, env: &mut Env) {
    for s in ss.iter() {
        env.push_stmt(s);
        match &s.val {
            StmtT::If {
                then_branch,
                else_branch,
                ..
            } => {
                declare(then_branch, env);
                declare(else_branch, env);
            }
            StmtT::Match {
                branches,
                default_branch,
                ..
            } => {
                for b in branches.iter() {
                    declare(&b.body, env);
                }
                declare(default_branch, env);
            }
            StmtT::While { body, .. } | StmtT::GotoBlock { body, .. } => declare(body, env),
            _ => {}
        }
    }
}

impl<'a> Flow<'a> {
    /// `env` has the parameters of `defn` in it.
    pub fn new(tds: &'a Typedefs<'a>, mut env: Env, defn: &FnDefn) -> Self {
        let mut touched = Touched::default();
        touch_stmts(&defn.body, &mut touched);
        declare(&defn.body, &mut env);
        let mut stores: HashMap<String, Vec<Rc<Expr>>> = HashMap::new();
        for (to, v) in &touched.stores {
            if let Some(r) = root(to) {
                stores.entry(r).or_default().push(v.clone());
            }
        }
        let names = defn.decl.args.iter().filter_map(|a| a.name.as_ref());
        Flow {
            tds,
            env,
            params: names.map(|n| n.val.to_string()).collect(),
            locals: touched.declared.clone(),
            stores,
        }
    }

    fn form_of(&self, e: &Expr) -> Form {
        self.env
            .infer_expr(e)
            .map_or(Form::Other, |t| self.form(&t.to_rc()))
    }

    fn form(&self, ty: &Type) -> Form {
        match &peel(self.tds, ty).val {
            TypeT::Int { .. } | TypeT::SizeT | TypeT::PtrdiffT => Form::Int,
            TypeT::Pointer(to, _)
                if matches!(self.tds.resolve(to).val, TypeT::Void)
                    || is_incomplete(self.tds, to) =>
            {
                Form::Opaque
            }
            TypeT::Pointer(..) => Form::Object,
            TypeT::FixedArray(..)
            | TypeT::FlexArray(_)
            | TypeT::TypeRef(TypeRefKind::Struct(_) | TypeRefKind::Union(_)) => Form::Aggregate,
            _ => Form::Other,
        }
    }

    /// What argument `e`, passed for a parameter of type `ty` that is or is not
    /// a pointer to `const`, gives away.
    pub fn passed(&self, e: &Expr, ty: &Type, is_const: bool) -> Origin {
        let mut out = Origin::default();
        match self.form(ty) {
            Form::Opaque if is_const => {}
            Form::Int | Form::Opaque => self.value(e, &mut out, &mut Seen::new()),
            Form::Object | Form::Aggregate => {
                for want in [Form::Int, Form::Opaque] {
                    self.contents(e, want, &mut out, &mut Seen::new());
                }
            }
            Form::Other => {}
        }
        out
    }

    /// What the integer or opaque pointer `e` may be the address of.
    fn value(&self, e: &Expr, out: &mut Origin, seen: &mut Seen) {
        let e = strip_vattr(e);
        match &e.val {
            ExprT::Cast(x, to) => {
                if matches!(peel(self.tds, to).val, TypeT::Bool) || is_zero(x) {
                    return;
                }
                match self.form_of(x) {
                    Form::Object | Form::Aggregate => out.known = true,
                    _ => self.value(x, out, seen),
                }
            }
            ExprT::Ref(l) => match &strip_vattr(l).val {
                ExprT::Deref(p) if self.form_of(p) != Form::Object => self.value(p, out, seen),
                _ => out.known = true,
            },
            ExprT::UnOp(UnOp::Neg | UnOp::BitNot, x) | ExprT::GhostSeq(_, x) => {
                self.value(x, out, seen)
            }
            ExprT::BinOp(
                BinOp::Eq | BinOp::LEq | BinOp::Lt | BinOp::LogAnd | BinOp::LogOr | BinOp::Implies,
                ..,
            ) => {}
            ExprT::BinOp(_, a, b) | ExprT::Cond(_, a, b) => {
                self.value(a, out, seen);
                self.value(b, out, seen);
            }
            ExprT::AssignExpr(_, b) => self.value(b, out, seen),
            ExprT::Var(_) | ExprT::Member(..) | ExprT::Index(..) | ExprT::Deref(_) => {
                // The operands of a distance between two pointers are neither.
                let form = self.form_of(e);
                if !matches!(form, Form::Int | Form::Opaque) {
                    return;
                }
                let outside = |r: &String| self.params.contains(r) || !self.locals.contains(r);
                let is_void = || {
                    let ty = self.env.infer_expr(e);
                    ty.is_ok_and(|t| is_void_ptr(self.tds, peel(self.tds, &t.to_rc())))
                };
                out.known |= root(e).as_ref().is_some_and(outside) && is_void();
                self.contents(e, form, out, seen);
            }
            _ => {}
        }
    }

    /// What the values of form `want` in the object that `e` is, or points at,
    /// may be the addresses of.
    fn contents(&self, e: &Expr, want: Form, out: &mut Origin, seen: &mut Seen) {
        let e = strip_vattr(e);
        match &e.val {
            ExprT::StructInit(_, fs) => {
                for (_, x) in fs {
                    self.stored(x, want, out, seen);
                }
            }
            ExprT::UnionInit(_, _, x) => self.stored(x, want, out, seen),
            ExprT::ArrayInit { elems, .. } => {
                for x in elems {
                    self.stored(x, want, out, seen);
                }
            }
            ExprT::Cond(_, a, b) => {
                self.contents(a, want, out, seen);
                self.contents(b, want, out, seen);
            }
            ExprT::AssignExpr(_, x) | ExprT::GhostSeq(_, x) => self.contents(x, want, out, seen),
            _ => {
                let Some(r) = root(e) else { return };
                if !seen.insert((r.clone(), want)) {
                    return;
                }
                for v in self.stores.get(&r).into_iter().flatten() {
                    self.stored(v, want, out, seen);
                }
                if self.params.contains(&r) {
                    out.params.insert(r);
                }
            }
        }
    }

    /// As `contents`, for a value `v` stored in the object.
    fn stored(&self, v: &Expr, want: Form, out: &mut Origin, seen: &mut Seen) {
        match self.form_of(v) {
            f if f == want => self.value(v, out, seen),
            Form::Object | Form::Aggregate => self.contents(v, want, out, seen),
            _ => {}
        }
    }
}

/// For each function, which parameters give what is passed for them to code of
/// unknown effect: all those of a function that is `assumed`, having neither a
/// body nor a contract, and those a body passes on for such a parameter.
pub(super) fn given_away(
    tds: &Typedefs,
    base: &Env,
    decls: &[Decl],
    assumed: impl Fn(&FnDecl) -> bool,
) -> HashMap<String, Vec<bool>> {
    let mut sigs: HashMap<&str, &FnDecl> = HashMap::new();
    let mut given: HashMap<String, Vec<bool>> = HashMap::new();
    for d in decls {
        let (decl, body) = match &d.val {
            DeclT::FnDefn(d) => (&d.decl, true),
            DeclT::FnDecl(d) => (d, false),
            _ => continue,
        };
        sigs.insert(&decl.name.val, decl);
        let name = &*decl.name.val;
        // Primitives of the model, whose effects it states.
        let known = matches!(
            name,
            "malloc" | "calloc" | "free" | "memcpy" | "memmove" | "wmemcpy" | "wmemmove"
        );
        let given_here = !body && !known && assumed(decl);
        given.insert(decl.name.val.to_string(), vec![given_here; decl.args.len()]);
    }
    // Parameter `p` of `f` is passed on for parameter `i` of `callee`.
    let mut passes_on = Vec::new();
    for d in decls {
        let DeclT::FnDefn(d) = &d.val else { continue };
        let mut touched = Touched::default();
        touch_stmts(&d.body, &mut touched);
        let mut env = base.clone();
        env.push_fn_decl_args_for_body(&d.decl);
        let flow = Flow::new(tds, env, d);
        for (callee, i, e) in &touched.passed {
            let Some(arg) = sigs.get(&*callee.val).and_then(|c| c.args.get(*i)) else {
                continue;
            };
            let from = flow.passed(e, &arg.ty, arg.mode == ParamMode::Const).params;
            for (p, a) in d.decl.args.iter().enumerate() {
                if a.name.as_ref().is_some_and(|n| from.contains(&*n.val)) {
                    passes_on.push((d.decl.name.val.to_string(), p, callee.val.to_string(), *i));
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for (f, p, callee, i) in &passes_on {
            if given[callee][*i]
                && let Some(g) = given.get_mut(f)
                && !g[*p]
            {
                g[*p] = true;
                changed = true;
            }
        }
        if !changed {
            return given;
        }
    }
}
