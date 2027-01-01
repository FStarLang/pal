//! C leaves the order in which most operands are evaluated to the compiler:
//! those of `+`, the arguments of a call, the two sides of an assignment. The
//! emitted code fixes one order, so what is proved about it says nothing of
//! the others unless they agree. This refuses an expression in which one
//! operand may write what another reads or writes (C11 6.5p2-3).
//!
//! What an operand touches is over-approximated: an object it names by its
//! path, one it reaches through a pointer by what the pointer may point to,
//! and what a call touches by the callee's contract, which is what says which
//! memory it is handed.

use super::*;

#[derive(Clone, PartialEq, Eq, Debug)]
enum Region {
    Local(String),
    Global(String),
    /// What a parameter pointed to on entry, where the contract owns it. Two
    /// of those are apart, and apart from every global, or only read.
    Param(String),
    /// The blocks that one allocation expression returns.
    Alloc(String),
    /// Where a variable that stays put throughout the expression points.
    /// Nothing else is known of it, so next to any other region it is unknown.
    Via(String),
    /// Wherever a pointer this pass does not follow leads.
    Unknown,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Step {
    Field(String),
    /// A member of a union, which shares its storage with the others.
    Arm(String),
    /// An element, with its index where that is a literal.
    At(Option<i128>),
}

/// An object, or the part of one that `path` leads to. Where the path stops
/// being known it is cut short and `closed`, and stands for all below it.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Place {
    region: Region,
    path: Vec<Step>,
    closed: bool,
    /// The type of what is accessed, where it is a scalar.
    scalar: Option<String>,
    /// Parts of it that a call says it leaves alone.
    except: Vec<Place>,
}

impl Place {
    fn whole(region: Region) -> Place {
        Place {
            region,
            path: Vec::new(),
            closed: false,
            scalar: None,
            except: Vec::new(),
        }
    }

    fn unknown() -> Place {
        Place::whole(Region::Unknown)
    }

    fn step(mut self, s: Step) -> Place {
        if !self.closed {
            self.path.push(s);
        }
        self
    }

    /// The same, as a place whose layout is not followed any further.
    fn close(mut self) -> Place {
        self.closed = true;
        self
    }

    /// Of a pointer's target: the target of that pointer moved by `by`
    /// elements.
    fn shift(mut self, by: Option<i128>) -> Place {
        if self.closed || by == Some(0) || self.region == Region::Unknown {
            return self;
        }
        match self.path.last_mut() {
            Some(Step::At(k)) => {
                *k = match (&*k, by) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    _ => None,
                }
            }
            // Past a single object is another one of whatever holds it.
            _ => {
                self.path.clear();
                self.closed = true;
            }
        }
        self
    }

    /// Anywhere in the same region.
    fn root(self) -> Place {
        Place::whole(self.region).close()
    }

    /// Of a pointer's target: the whole array it lies in.
    fn extent(mut self) -> Place {
        if !self.closed && matches!(self.path.last(), Some(Step::At(_))) {
            self.path.pop();
        }
        self
    }
}

/// What evaluating an expression touches. `pending` are the writes of its own
/// operators, which C orders before nothing but the next sequence point;
/// those of a call are over when it returns.
#[derive(Default, Clone)]
struct Effects {
    reads: Vec<Place>,
    writes: Vec<Place>,
    pending: Vec<Place>,
}

impl Effects {
    fn and(mut self, o: Effects) -> Effects {
        self.reads.extend(o.reads);
        self.writes.extend(o.writes);
        self.pending.extend(o.pending);
        self
    }
}

/// An operand, for a diagnostic, with what it touches.
type Operand<'e> = (&'e Rc<Expr>, Effects);

struct Order<'a> {
    tds: &'a Typedefs<'a>,
    callees: &'a HashMap<String, Callee>,
    env: Env,
    /// The parameters whose pointees the contract owns.
    owned: HashSet<String>,
    params: HashSet<String>,
    /// Whether this function holds memory that no argument of a call need
    /// lead to: a call through a pointer may be given it.
    open: bool,
    /// Everything assigned to each variable, and the locals whose address is
    /// taken.
    sources: HashMap<String, Vec<Rc<Expr>>>,
    exposed: HashSet<String>,
    /// Operands the front end evaluates ahead of the statement they belong
    /// to, until that statement is reached.
    ahead: Vec<(String, Rc<Expr>)>,
    /// The variables the expression at hand assigns.
    moving: HashSet<String>,
}

/// Whether the front end made this variable to hold an operand of the
/// statement that follows.
fn holds_operand(name: &str) -> bool {
    [
        "__pal_rvalue_",
        "__pal_vararg_",
        "__pal_lhs_",
        "__pal_compound_",
    ]
    .iter()
    .any(|p| name.starts_with(p))
}

fn operands(e: &Expr) -> Vec<&Rc<Expr>> {
    match &e.val {
        ExprT::PreIncr(x)
        | ExprT::PostIncr(x)
        | ExprT::PreDecr(x)
        | ExprT::PostDecr(x)
        | ExprT::Free(x)
        | ExprT::MallocArray(_, x)
        | ExprT::CallocArray(_, x)
        | ExprT::MallocFlex(_, x)
        | ExprT::CallocFlex(_, x)
        | ExprT::ContainerOf(x, _, _)
        | ExprT::UnionInit(_, _, x)
        | ExprT::MemsetZero(_, x)
        | ExprT::MemsetFill(_, x, _) => vec![x],
        ExprT::Memset(_, a, b, c) => vec![a, b, c],
        ExprT::StructInit(_, fs) => fs.iter().map(|(_, x)| x).collect(),
        ExprT::ArrayInit { elems, .. } => elems.iter().collect(),
        _ => expr_operands(e),
    }
}

fn index_lit(e: &Expr) -> Option<i128> {
    int_lit(e).map(i128::from)
}

fn mentions(e: &Expr, x: &str) -> bool {
    matches!(&e.val, ExprT::Var(v) if &*v.val == x) || operands(e).iter().any(|o| mentions(o, x))
}

fn paths_meet(a: &Place, b: &Place) -> bool {
    for (x, y) in a.path.iter().zip(&b.path) {
        match (x, y) {
            (Step::At(Some(i)), Step::At(Some(j))) if i != j => return false,
            (Step::Field(f), Step::Field(g)) if f != g => return false,
            (Step::Arm(f), Step::Arm(g)) if f == g => {}
            (Step::At(_), Step::At(_)) | (Step::Field(_), Step::Field(_)) => {}
            // Two views of one object.
            _ => return true,
        }
    }
    true
}

/// The variables that the operators in `e` assign.
fn assigned(e: &Rc<Expr>, out: &mut HashSet<String>) {
    if let ExprT::AssignExpr(x, _)
    | ExprT::PreIncr(x)
    | ExprT::PostIncr(x)
    | ExprT::PreDecr(x)
    | ExprT::PostDecr(x) = &e.val
    {
        out.extend(lvalue_name(x));
    }
    for x in operands(e) {
        assigned(x, out);
    }
}

/// Whether `b` is all inside `a`, for certain.
fn contains(a: &Place, b: &Place) -> bool {
    a.region == b.region
        && a.region != Region::Unknown
        && !a.closed
        && b.path.starts_with(&a.path)
        && !a.path.contains(&Step::At(None))
}

/// `e` with each variable `f` has an expression for replaced, if `e` is a
/// place that stays where it is: it goes through no pointer but those.
fn instantiate(e: &Rc<Expr>, f: &dyn Fn(&str) -> Option<Rc<Expr>>) -> Option<Rc<Expr>> {
    let given = |x: &Rc<Expr>| match &strip_vattr(x).val {
        ExprT::Var(v) => f(&v.val),
        _ => None,
    };
    let v = match &e.val {
        ExprT::Var(v) => return Some(f(&v.val).unwrap_or_else(|| e.clone())),
        ExprT::VAttr(_, x) => return instantiate(x, f),
        ExprT::Deref(x) => ExprT::Deref(given(x)?),
        ExprT::Member(x, n) => ExprT::Member(instantiate(x, f)?, n.clone()),
        ExprT::Index(x, i) if index_lit(i).is_some() => ExprT::Index(given(x)?, i.clone()),
        _ => return None,
    };
    Some(v.with_loc(e.loc.clone()))
}

/// The objects `x` in the clauses `x == _old(x)` of a postcondition.
pub(super) fn kept(ensures: &Exprs) -> Vec<Rc<Expr>> {
    fn go(e: &Rc<Expr>, out: &mut Vec<Rc<Expr>>) {
        match &e.val {
            ExprT::VAttr(_, x) => go(x, out),
            ExprT::Cast(x, _) if matches!(x.val, ExprT::BinOp(..)) => go(x, out),
            ExprT::BinOp(BinOp::LogAnd, a, b) => {
                go(a, out);
                go(b, out);
            }
            ExprT::BinOp(BinOp::Eq, a, b) => {
                for (now, old) in [(a, b), (b, a)] {
                    if let ExprT::Old(x) = &strip_vattr(old).val
                        && x.to_string() == now.to_string()
                    {
                        out.push(now.clone());
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for e in ensures {
        go(e, &mut out);
    }
    out
}

/// Whether all the ownership a contract words itself is points-tos of integers
/// that come back with the values they went in with, so that the call only
/// reads what they cover.
pub(super) fn returns_spliced(tds: &Typedefs, decl: &FnDecl) -> bool {
    const INTS: [&str; 10] = [
        "int8_t", "int16_t", "int32_t", "int64_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
        "size_t", "bool",
    ];
    fn owned(tds: &Typedefs, clauses: &Exprs) -> Option<Vec<String>> {
        let mut out = Vec::new();
        for e in clauses {
            if !refine_states_own(tds, e) {
                continue;
            }
            let mut text = String::new();
            for t in &slprop_refine(tds, e)?.tokens {
                match t {
                    InlinePulseToken::Verbatim(t) => text += &format!(" {}", t.text.val),
                    InlinePulseToken::RValueAntiquot { expr, .. }
                    | InlinePulseToken::LValueAntiquot { expr, .. } => {
                        // A name or an address; other values may change.
                        text += match &strip_vattr(expr).val {
                            ExprT::Var(_) => " ",
                            ExprT::Ref(x) if matches!(x.val, ExprT::Var(_)) => " ",
                            _ => " _ ",
                        };
                        text += &format!("$({})", expr);
                    }
                    _ => return None,
                }
            }
            for part in text.replace("* *", "**").split("**") {
                let words: Vec<&str> = part.split_whitespace().collect();
                let head = *words.first()?;
                if head == "pure" {
                    continue;
                }
                let scalar = head
                    .strip_suffix("_pts_to")
                    .is_some_and(|t| INTS.contains(&t));
                let varies = |w: &&str| {
                    w.split(|c: char| !(c.is_alphanumeric() || c == '_'))
                        .any(|w| matches!(w, "_" | "exists" | "forall" | "fun"))
                };
                if !scalar || words.iter().any(varies) {
                    return None;
                }
                out.push(words.join(" "));
            }
        }
        out.sort();
        Some(out)
    }
    owned(tds, &decl.requires).is_some_and(|r| owned(tds, &decl.ensures) == Some(r))
}

/// Refuse a body with an expression whose operands may interfere.
pub(super) fn check(
    tds: &Typedefs,
    env: &Env,
    defn: &FnDefn,
    granted: &HashSet<String>,
    spliced_own: bool,
    callees: &HashMap<String, Callee>,
) -> Result<(), String> {
    let named = |f: &dyn Fn(&FnArg) -> bool| -> HashSet<String> {
        let args = defn.decl.args.iter().filter(|a| f(a));
        args.filter_map(|a| a.name.as_ref())
            .map(|n| n.val.to_string())
            .collect()
    };
    let mut o = Order {
        tds,
        callees,
        env: env.clone(),
        owned: named(&|a| {
            a.name.as_ref().is_some_and(|n| granted.contains(&*n.val))
                && !is_plain(tds, &a.ty)
                && !is_arrayptr(tds, &a.ty)
        }),
        params: named(&|_| true),
        open: spliced_own
            || callees
                .get(&*defn.decl.name.val)
                .is_none_or(|c| !c.globals.is_empty()),
        sources: HashMap::new(),
        exposed: HashSet::new(),
        ahead: Vec::new(),
        moving: HashSet::new(),
    };
    o.collect(&defn.body);
    o.stmts(&defn.body)
}

impl Order<'_> {
    /// Record what every variable is assigned and which locals have their
    /// address taken, anywhere in the body.
    fn collect(&mut self, ss: &Stmts) {
        let env = self.env.clone();
        for s in ss {
            let (exprs, bodies): (Vec<&Rc<Expr>>, Vec<&Stmts>) = match &s.val {
                StmtT::Call(e) | StmtT::Return(Some(e)) => (vec![e], vec![]),
                StmtT::Let(x, _, e) => {
                    self.source(&x.val, e);
                    (vec![e], vec![])
                }
                StmtT::DeclStackArray { name, size, .. } => {
                    self.sources.insert(format!("{}[]", name.val), Vec::new());
                    (vec![size], vec![])
                }
                StmtT::Assign(x, e) => {
                    if let ExprT::Var(v) = &strip_vattr(x).val {
                        self.source(&v.val, e);
                    }
                    self.expose(x, false);
                    (vec![e], vec![])
                }
                StmtT::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => (vec![cond], vec![then_branch, else_branch]),
                StmtT::Match {
                    scrutinee,
                    branches,
                    default_branch,
                    ..
                } => (
                    vec![scrutinee],
                    branches
                        .iter()
                        .map(|b| &*b.body)
                        .chain([&**default_branch])
                        .collect(),
                ),
                StmtT::While { cond, body, .. } => (vec![cond], vec![body]),
                StmtT::GotoBlock { body, .. } => (vec![], vec![body]),
                _ => (vec![], vec![]),
            };
            for e in exprs {
                self.expose(e, true);
            }
            for b in bodies {
                self.collect(b);
            }
            self.env.push_stmt(s);
        }
        self.env = env;
    }

    fn source(&mut self, x: &str, e: &Rc<Expr>) {
        self.sources
            .entry(x.to_string())
            .or_default()
            .push(e.clone());
    }

    /// `used` is whether the value of `e` is wanted, rather than its place.
    fn expose(&mut self, e: &Rc<Expr>, used: bool) {
        match &e.val {
            ExprT::AssignExpr(x, r) => {
                if let ExprT::Var(v) = &strip_vattr(x).val {
                    self.source(&v.val, r);
                }
                self.expose(x, false);
                self.expose(r, true);
                return;
            }
            ExprT::PreIncr(x) | ExprT::PostIncr(x) | ExprT::PreDecr(x) | ExprT::PostDecr(x) => {
                if let ExprT::Var(v) = &strip_vattr(x).val {
                    self.source(&v.val, e);
                }
                return self.expose(x, false);
            }
            ExprT::Ref(x) => {
                self.exposed.extend(lvalue_base(x));
                return self.expose(x, false);
            }
            ExprT::Member(x, _) => return self.expose(x, false),
            ExprT::Index(b, i) => {
                let array = self.is_array(b);
                self.expose(b, !array);
                return self.expose(i, true);
            }
            _ => {}
        }
        if used && self.is_array(e) {
            self.exposed.extend(lvalue_base(e));
        }
        for x in operands(e) {
            self.expose(x, true);
        }
    }

    fn ty(&self, e: &Expr) -> Option<Rc<Type>> {
        self.env.infer_expr(e).ok().map(|t| t.to_rc())
    }

    /// Whether an lvalue is an array object, whose value is its address.
    fn is_array(&self, e: &Expr) -> bool {
        match &strip_vattr(e).val {
            ExprT::Var(v) if self.env.lookup_var(v).is_none() => self
                .env
                .lookup_global_var(v)
                .is_some_and(global_var_is_array),
            ExprT::Var(v) if self.sources.contains_key(&format!("{}[]", v.val)) => true,
            _ => self.ty(e).is_some_and(|t| {
                matches!(
                    peel(self.tds, &t).val,
                    TypeT::FixedArray(..) | TypeT::FlexArray(_)
                )
            }),
        }
    }

    fn is_pointer(&self, t: &Type) -> bool {
        matches!(peel(self.tds, t).val, TypeT::Pointer(..))
    }

    /// The places an lvalue may denote.
    fn places(&self, e: &Expr, seen: &mut Vec<String>) -> Vec<Place> {
        match &e.val {
            ExprT::Var(v) => vec![Place::whole(if self.env.lookup_var(v).is_some() {
                Region::Local(v.val.to_string())
            } else {
                Region::Global(v.val.to_string())
            })],
            ExprT::VAttr(_, x) => self.places(x, seen),
            ExprT::Deref(p) => self.targets(p, seen),
            ExprT::Member(b, f) => {
                let name = f.val.to_string();
                let step = match self.ty(b).map(|t| peel(self.tds, &t).val.clone()) {
                    Some(TypeT::TypeRef(TypeRefKind::Struct(_))) => Step::Field(name),
                    _ => Step::Arm(name),
                };
                self.places(b, seen)
                    .into_iter()
                    .map(|p| p.step(step.clone()))
                    .collect()
            }
            ExprT::Index(b, i) => {
                let by = index_lit(i);
                self.targets(b, seen)
                    .into_iter()
                    .map(|p| p.shift(by))
                    .collect()
            }
            _ => vec![Place::unknown()],
        }
    }

    /// The places the value of a pointer expression may point to.
    fn targets(&self, e: &Expr, seen: &mut Vec<String>) -> Vec<Place> {
        if self.is_array(e) {
            return self
                .places(e, seen)
                .into_iter()
                .map(|p| p.step(Step::At(Some(0))))
                .collect();
        }
        match &e.val {
            ExprT::VAttr(_, x) | ExprT::GhostSeq(_, x) => self.targets(x, seen),
            ExprT::Ref(x) => self.places(x, seen),
            ExprT::AssignExpr(_, x) => self.targets(x, seen),
            ExprT::PreIncr(x) | ExprT::PostIncr(x) | ExprT::PreDecr(x) | ExprT::PostDecr(x) => self
                .targets(x, seen)
                .into_iter()
                .map(|p| p.shift(None))
                .collect(),
            ExprT::Cond(_, a, b) => {
                let mut out = self.targets(a, seen);
                out.extend(self.targets(b, seen));
                out
            }
            ExprT::BinOp(op @ (BinOp::Add | BinOp::Sub), a, b)
                if self.ty(e).is_some_and(|t| self.is_pointer(&t)) =>
            {
                let (p, i) =
                    match self.ty(a).is_some_and(|t| self.is_pointer(&t)) || self.is_array(a) {
                        true => (a, b),
                        false => (b, a),
                    };
                let by = index_lit(i).map(|k| if *op == BinOp::Sub { -k } else { k });
                self.targets(p, seen)
                    .into_iter()
                    .map(|p| p.shift(by))
                    .collect()
            }
            ExprT::Cast(x, to) => {
                let from = self.ty(x);
                let same = from.as_ref().is_some_and(|f| {
                    match (&peel(self.tds, f).val, &peel(self.tds, to).val) {
                        (TypeT::Pointer(a, _), TypeT::Pointer(b, _)) => {
                            let name = |t| palow_name(self.tds, t);
                            name(a).is_some() && name(a) == name(b)
                        }
                        _ => false,
                    }
                });
                let pointer = from.is_some_and(|f| self.is_pointer(&f)) || self.is_array(x);
                match (pointer, is_zero(x)) {
                    (true, _) if same => self.targets(x, seen),
                    // Another type's view of the array the pointer is into.
                    (true, _) => self
                        .targets(x, seen)
                        .into_iter()
                        .map(|p| p.extent().close())
                        .collect(),
                    (_, true) => Vec::new(),
                    _ => vec![Place::unknown()],
                }
            }
            ExprT::Malloc(_)
            | ExprT::MallocArray(..)
            | ExprT::Calloc(_)
            | ExprT::CallocArray(..)
            | ExprT::MallocFlex(..)
            | ExprT::CallocFlex(..) => {
                vec![Place::whole(Region::Alloc(loc_tag(e))).step(Step::At(Some(0)))]
            }
            ExprT::IntLit(..) if is_zero(e) => Vec::new(),
            ExprT::ArrayInit { .. } | ExprT::StructInit(..) | ExprT::UnionInit(..) => Vec::new(),
            ExprT::Var(v) => {
                let name = v.val.to_string();
                if self.env.lookup_var(v).is_none() || self.exposed.contains(&name) {
                    return vec![Place::unknown()];
                }
                if seen.contains(&name) {
                    // A pointer that moves: anywhere in what it started in.
                    seen.push(String::new());
                    return Vec::new();
                }
                let depth = seen.len();
                if depth > 16 {
                    return vec![Place::unknown()];
                }
                seen.push(name.clone());
                let mut out = Vec::new();
                if self.owned.contains(&name) {
                    out.push(Place::whole(Region::Param(name.clone())).step(Step::At(Some(0))));
                } else if self.params.contains(&name) || !self.sources.contains_key(&name) {
                    out.push(Place::unknown());
                }
                for s in self.sources.get(&name).into_iter().flatten() {
                    out.extend(self.targets(s, seen));
                }
                if depth > 0 {
                    seen.retain(|s| *s != name);
                } else {
                    if seen.iter().any(|s| s.is_empty()) {
                        out = out.into_iter().map(Place::root).collect();
                    }
                    seen.clear();
                    let unknown = |p: &Place| p.region == Region::Unknown;
                    if out.iter().any(unknown) && !self.moving.contains(&name) {
                        return vec![Place::whole(Region::Via(name)).step(Step::At(Some(0)))];
                    }
                }
                out.dedup();
                out
            }
            _ => vec![Place::unknown()],
        }
    }

    /// What reading or writing the lvalue `e` touches.
    fn accessed(&self, e: &Expr) -> Vec<Place> {
        let scalar = self.ty(e).and_then(|t| self.scalar(&t));
        let mut at = self.places(e, &mut Vec::new());
        for p in &mut at {
            // One object is viewed at another type through a cast or a union.
            if !p.closed && !p.path.iter().any(|s| matches!(s, Step::Arm(_))) {
                p.scalar = scalar.clone();
            }
        }
        at
    }

    fn scalar(&self, t: &Type) -> Option<String> {
        match &peel(self.tds, t).val {
            TypeT::Bool
            | TypeT::Int { .. }
            | TypeT::Float { .. }
            | TypeT::SizeT
            | TypeT::PtrdiffT
            | TypeT::Pointer(..) => palow_name(self.tds, t),
            _ => None,
        }
    }

    fn meet(&self, a: &Place, b: &Place) -> bool {
        if a.except.iter().any(|x| contains(x, b)) || b.except.iter().any(|x| contains(x, a)) {
            return false;
        }
        // Each is accessed with the ownership of an object of its type, and
        // that is never of the same bytes at two scalar types at once.
        if a.region != b.region
            && let (Some(x), Some(y)) = (&a.scalar, &b.scalar)
            && x != y
        {
            return false;
        }
        match (&a.region, &b.region) {
            (x, y) if x == y && *x != Region::Unknown => paths_meet(a, b),
            (Region::Unknown | Region::Via(_), Region::Local(x))
            | (Region::Local(x), Region::Unknown | Region::Via(_)) => self.exposed.contains(x),
            (Region::Unknown | Region::Via(_), _) | (_, Region::Unknown | Region::Via(_)) => true,
            _ => false,
        }
    }

    fn any_meet(&self, a: &[Place], b: &[Place]) -> bool {
        a.iter().any(|x| b.iter().any(|y| self.meet(x, y)))
    }

    /// The effects of operands evaluated in no particular order.
    fn unordered(&self, xs: Vec<Operand>) -> Result<Effects, String> {
        for (i, (a, ea)) in xs.iter().enumerate() {
            for (b, eb) in &xs[i + 1..] {
                if self.any_meet(&ea.writes, &eb.reads)
                    || self.any_meet(&ea.writes, &eb.writes)
                    || self.any_meet(&ea.reads, &eb.writes)
                {
                    return Err(format!(
                        "C does not say which of `{}` and `{}` is evaluated first, and one may \
                         write what the other uses; give one of them a statement of its own{}",
                        a,
                        b,
                        loc_tag(a)
                    ));
                }
            }
        }
        Ok(xs
            .into_iter()
            .fold(Effects::default(), |x, (_, y)| x.and(y)))
    }

    /// Effects in the order C puts them, with a sequence point between.
    fn then(a: Effects, b: Effects) -> Effects {
        let pending = b.pending.clone();
        Effects {
            pending,
            ..a.and(b)
        }
    }

    /// Evaluating an lvalue as far as its address.
    fn address(&mut self, e: &Rc<Expr>) -> Result<Effects, String> {
        match &e.val {
            ExprT::Var(v) => match self.take_ahead(&v.val) {
                Some(init) => self.value(&init),
                None => Ok(Effects::default()),
            },
            ExprT::Member(x, _) | ExprT::VAttr(_, x) => self.address(x),
            ExprT::Deref(p) => self.value(p),
            ExprT::Index(b, i) => {
                let eb = self.value(b)?;
                let ei = self.value(i)?;
                self.unordered(vec![(b, eb), (i, ei)])
            }
            _ => self.value(e),
        }
    }

    fn take_ahead(&mut self, name: &str) -> Option<Rc<Expr>> {
        let i = self.ahead.iter().position(|(n, _)| n == name)?;
        Some(self.ahead.remove(i).1)
    }

    /// A store to `x` by an operator, after evaluating what `before` covers.
    fn store(&self, e: &Expr, x: &Rc<Expr>, mut before: Effects) -> Result<Effects, String> {
        let at = self.accessed(x);
        if self.any_meet(&before.pending, &at) {
            return Err(format!(
                "`{}` may write `{}` twice with no sequence point between{}",
                e,
                x,
                loc_tag(e)
            ));
        }
        before.writes.extend(at.iter().cloned());
        before.pending.extend(at);
        Ok(before)
    }

    fn values(&mut self, xs: &[&Rc<Expr>]) -> Result<Effects, String> {
        let mut out = Vec::new();
        for x in xs {
            out.push((*x, self.value(x)?));
        }
        self.unordered(out)
    }

    fn value(&mut self, e: &Rc<Expr>) -> Result<Effects, String> {
        match &e.val {
            ExprT::Var(_)
            | ExprT::Deref(_)
            | ExprT::Member(..)
            | ExprT::Index(..)
            | ExprT::VAttr(..) => {
                let mut out = self.address(e)?;
                if !self.is_array(e) {
                    out.reads.extend(self.accessed(e));
                }
                Ok(out)
            }
            ExprT::Ref(x) => self.address(x),
            ExprT::BinOp(BinOp::LogAnd | BinOp::LogOr | BinOp::Implies | BinOp::Elvis, a, b) => {
                let a = self.value(a)?;
                Ok(Self::then(a, self.value(b)?))
            }
            ExprT::Cond(c, a, b) => {
                let c = self.value(c)?;
                let a = self.value(a)?;
                let arms = a.and(self.value(b)?);
                Ok(Self::then(c, arms))
            }
            ExprT::AssignExpr(l, r) => self.assign(e, l, r, &[]),
            ExprT::PreIncr(x) | ExprT::PostIncr(x) | ExprT::PreDecr(x) | ExprT::PostDecr(x) => {
                let mut before = self.address(x)?;
                before.reads.extend(self.accessed(x));
                self.store(e, x, before)
            }
            ExprT::FnCall(n, args) => {
                let before = self.arguments(args.iter().collect())?;
                Ok(before.and(self.call(&n.val, args)))
            }
            ExprT::FnPtrCall(f, args) => {
                let before = self.arguments(std::iter::once(f).chain(args).collect())?;
                let mut own = Effects::default();
                for a in args {
                    own.reads.extend(self.passed(a));
                }
                if self.open {
                    own.reads.push(Place::unknown());
                }
                own.writes = own.reads.clone();
                Ok(before.and(own))
            }
            ExprT::Memset(_, p, ..) | ExprT::MemsetZero(_, p) | ExprT::MemsetFill(_, p, _) => {
                let mut out = self.arguments(operands(e))?;
                out.writes.extend(self.passed(p));
                Ok(out)
            }
            ExprT::Free(p) => {
                let mut out = self.arguments(vec![p])?;
                out.writes
                    .extend(self.passed(p).into_iter().map(Place::root));
                Ok(out)
            }
            ExprT::InlinePulse(..) => Ok(Effects {
                reads: vec![Place::unknown()],
                writes: vec![Place::unknown()],
                pending: Vec::new(),
            }),
            _ => self.values(&operands(e)),
        }
    }

    /// The arguments of a call, which are done with when its body starts.
    fn arguments(&mut self, xs: Vec<&Rc<Expr>>) -> Result<Effects, String> {
        let mut out = self.values(&xs)?;
        out.pending.clear();
        Ok(out)
    }

    /// The memory a callee is handed with an argument.
    fn passed(&self, a: &Rc<Expr>) -> Vec<Place> {
        self.pointees(a).into_iter().map(Place::extent).collect()
    }

    fn pointees(&self, a: &Rc<Expr>) -> Vec<Place> {
        let pointer = self.is_array(a) || self.ty(a).is_none_or(|t| self.is_pointer(&t));
        match pointer {
            true => self.targets(a, &mut Vec::new()),
            false => Vec::new(),
        }
    }

    /// What the body of a named function touches.
    fn call(&self, name: &str, args: &Exprs) -> Effects {
        let mut out = Effects::default();
        let pure = self.tds.pure_fns.contains(name);
        let Some(c) = self.callees.get(name) else {
            for a in args {
                let at = self.passed(a);
                if !pure {
                    out.writes.extend(at.iter().cloned());
                }
                out.reads.extend(at);
            }
            return out;
        };
        let quiet = c.returns_spliced;
        let kept: Vec<Place> = c
            .kept
            .iter()
            .filter_map(|x| {
                let arg = |n: &str| {
                    let i = c.params.iter().position(|p| p == n)?;
                    args.get(i).cloned()
                };
                let x = instantiate(x, &arg)?;
                // Equal numbers need not be the same bytes.
                let float = matches!(peel(self.tds, &*self.ty(&x)?).val, TypeT::Float { .. });
                match <[Place; 1]>::try_from(self.places(&x, &mut Vec::new())) {
                    Ok([p]) if !float => Some(p),
                    _ => None,
                }
            })
            .collect();
        let except = |mut p: Place| {
            p.except = kept.clone();
            p
        };
        let mut deep = !quiet && (c.spliced_own || c.reaches_container);
        for (i, a) in args.iter().enumerate() {
            let is = |xs: &Vec<bool>| xs.get(i) == Some(&true);
            let one = !is(&c.arr_args) && !is(&c.arrayptr_args) && !is(&c.plain_ptrs);
            let at = match one && !self.is_array(a) {
                true => self.pointees(a),
                false => self.passed(a),
            };
            if !(pure || is(&c.consts)) {
                out.writes.extend(at.iter().cloned().map(except));
            }
            out.reads.extend(at);
            deep |= is(&c.union_owns)
                || is(&c.refined_pointees)
                || c.arg_tys.get(i).is_some_and(|t| self.owns_deep(t));
        }
        if !pure {
            let globals = c
                .globals
                .iter()
                .map(|g| Place::whole(Region::Global(g.clone())));
            out.reads.extend(globals.clone());
            if !quiet {
                out.writes.extend(globals.map(except));
            }
            if c.spliced_own {
                out.reads.push(Place::unknown());
            }
            if deep {
                out.reads.push(Place::unknown());
                out.writes.push(Place::unknown());
            }
        }
        out
    }

    /// Whether the ownership that comes with a value of this type goes on
    /// through the pointers in it.
    fn owns_deep(&self, t: &Type) -> bool {
        fn go(tds: &Typedefs, t: &Type, fuel: u32) -> bool {
            fuel == 0
                || match &peel(tds, t).val {
                    TypeT::Pointer(to, _) | TypeT::FixedArray(to, _) | TypeT::FlexArray(to) => {
                        go(tds, to, fuel - 1)
                    }
                    TypeT::TypeRef(TypeRefKind::Struct(n)) => {
                        tds.owning_fields.iter().any(|(s, _)| **s == *n.val)
                            || tds.structs.get(&*n.val).is_some_and(|si| {
                                si.fields.iter().any(|f| {
                                    !matches!(peel(tds, &f.ty).val, TypeT::Pointer(..))
                                        && go(tds, &f.ty, fuel - 1)
                                })
                            })
                    }
                    TypeT::TypeRef(TypeRefKind::Union(_)) => true,
                    _ => false,
                }
        }
        go(self.tds, t, 8)
    }

    /// An expression on its own, with the operands evaluated ahead of it put
    /// back where it uses them. One it does not use is a variadic argument,
    /// which is dropped from its call: as one more argument of the outermost
    /// call, or failing one, as an operand beside the whole.
    fn root(&mut self, e: &Rc<Expr>) -> Result<Effects, String> {
        let used = |x: &str| {
            mentions(e, x)
                || self
                    .ahead
                    .iter()
                    .any(|(n, init)| n != x && mentions(init, x))
        };
        let (kept, dropped): (Vec<_>, Vec<_>) =
            self.ahead.iter().cloned().partition(|(n, _)| used(n));
        let dropped: Vec<_> = dropped.into_iter().map(|(_, x)| x).collect();
        self.ahead = kept;
        self.moving.clear();
        for x in self.ahead.iter().map(|(_, x)| x).chain(&dropped).chain([e]) {
            assigned(x, &mut self.moving);
        }
        self.beside(e, &dropped)
    }

    fn beside(&mut self, e: &Rc<Expr>, dropped: &[Rc<Expr>]) -> Result<Effects, String> {
        if dropped.is_empty() {
            return self.value(e);
        }
        match &strip_casts(e).val {
            ExprT::AssignExpr(l, r) => self.assign(e, l, r, dropped),
            ExprT::FnCall(n, args) => {
                let before = self.arguments(dropped.iter().chain(args).collect())?;
                Ok(before.and(self.call(&n.val, args)))
            }
            _ => self.values(&dropped.iter().chain([e]).collect::<Vec<_>>()),
        }
    }

    fn assign(
        &mut self,
        e: &Rc<Expr>,
        l: &Rc<Expr>,
        r: &Rc<Expr>,
        dropped: &[Rc<Expr>],
    ) -> Result<Effects, String> {
        let at = self.address(l)?;
        // A compound assignment names its target on both sides, but evaluates
        // it once, before it reads it.
        if let ExprT::BinOp(_, again, by) = &strip_casts(r).val
            && strip_casts(again).to_string() == l.to_string()
        {
            let ahead = self.ahead.clone();
            let old = self.value(again)?;
            if old.writes.is_empty() {
                let by_effects = self.beside(by, dropped)?;
                self.unordered(vec![(again, old.clone()), (by, by_effects.clone())])?;
                let before = self.unordered(vec![(l, at), (by, by_effects)])?;
                return self.store(e, l, before.and(old));
            }
            self.ahead = ahead;
        }
        let v = self.beside(r, dropped)?;
        let before = self.unordered(vec![(l, at), (r, v)])?;
        self.store(e, l, before)
    }

    fn stmts(&mut self, ss: &Stmts) -> Result<(), String> {
        let env = self.env.clone();
        for s in ss {
            match &s.val {
                StmtT::Let(x, _, e) if holds_operand(&x.val) => {
                    self.ahead.push((x.val.to_string(), e.clone()))
                }
                StmtT::Assign(x, e) if matches!(&x.val, ExprT::Var(v) if holds_operand(&v.val)) => {
                    self.ahead
                        .push((lvalue_name(x).unwrap_or_default(), e.clone()))
                }
                StmtT::Call(e) | StmtT::Return(Some(e)) | StmtT::Let(_, _, e) => {
                    self.root(e)?;
                }
                StmtT::DeclStackArray { size, .. } => {
                    self.root(size)?;
                }
                StmtT::Assign(l, r) => {
                    let e = ExprT::AssignExpr(l.clone(), r.clone()).with_loc(s.loc.clone());
                    self.root(&e)?;
                }
                StmtT::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.root(cond)?;
                    self.stmts(then_branch)?;
                    self.stmts(else_branch)?;
                }
                StmtT::Match {
                    scrutinee,
                    branches,
                    default_branch,
                    ..
                } => {
                    self.root(scrutinee)?;
                    for b in branches.iter() {
                        self.stmts(&b.body)?;
                    }
                    self.stmts(default_branch)?;
                }
                StmtT::While { cond, body, .. } => {
                    self.root(cond)?;
                    self.stmts(body)?;
                }
                StmtT::GotoBlock { body, .. } => self.stmts(body)?,
                StmtT::Decl(..)
                | StmtT::ScopeEnd(_)
                | StmtT::Assert(_)
                | StmtT::GhostStmt(_)
                | StmtT::Return(None)
                | StmtT::Break
                | StmtT::Continue
                | StmtT::Goto(_)
                | StmtT::Label { .. }
                | StmtT::Error => {}
            }
            self.env.push_stmt(s);
        }
        self.env = env;
        Ok(())
    }
}
