//! Gives a block-scope local that reuses the name of an earlier, already dead
//! local a name of its own.
//!
//! The IR has no block scopes: the frontend splices a plain `{ ... }` block,
//! and the declarations of a `for` header, into the enclosing statement list,
//! leaving a `ScopeEnd` where a local whose address is taken ends.
//! It refuses real shadowing there, so when one list declares a name twice the
//! earlier object's scope has ended -- `{ int i; } { int i; }`, or two
//! `for (int i = ...)` loops. Later passes know a variable by its name, though,
//! and would take both declarations for one object. So the later one, and
//! every use of the name after it in the same list, is renamed.
//!
//! A local with the name of a global is renamed for the same reason. The
//! frontend has done so where the global is in scope, as only it knows where
//! the local's scope ends (`resolveShadowing`). What is left here is a local
//! whose function does not see the global -- another file declares it, or a
//! later line -- so every use of the name in the list is the local's.
//!
//! A parameter with the name of a global is renamed throughout its function,
//! contract included: the emitter grants a function the globals its text names.
//! A `_let`'s parameters are renamed likewise.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ir::*;
use crate::pass::merge::{
    rename_expr_in_place, rename_inline_pulse_in_place, rename_type_in_place,
};

type Renames = HashMap<Rc<str>, Rc<Ident>>;

fn decl_name(stmt: &Stmt) -> Option<&Rc<Ident>> {
    match &stmt.val {
        StmtT::Decl(n, _) | StmtT::Let(n, _, _) => Some(n),
        StmtT::DeclStackArray { name, .. } => Some(name),
        _ => None,
    }
}

fn has_reuse(list: &Stmts, globals: &HashSet<Rc<str>>) -> bool {
    let mut seen = globals.clone();
    list.iter().any(|s| {
        decl_name(s).is_some_and(|n| !seen.insert(n.val.clone()))
            || match &s.val {
                StmtT::If {
                    then_branch,
                    else_branch,
                    ..
                } => has_reuse(then_branch, globals) || has_reuse(else_branch, globals),
                StmtT::Match {
                    branches,
                    default_branch,
                    ..
                } => {
                    branches.iter().any(|b| has_reuse(&b.body, globals))
                        || has_reuse(default_branch, globals)
                }
                StmtT::While { body, .. } | StmtT::GotoBlock { body, .. } => {
                    has_reuse(body, globals)
                }
                _ => false,
            }
    })
}

fn exprs(es: &mut Exprs, renames: &Renames) {
    for e in es {
        rename_expr_in_place(Rc::make_mut(e), renames);
    }
}

struct Names {
    /// The combined program's globals.
    globals: HashSet<Rc<str>>,
    used: HashSet<Rc<str>>,
    /// The new names, each with the source's.
    fresh: Vec<(Rc<str>, Rc<str>)>,
}

impl Names {
    fn fresh(&mut self, n: &Ident) -> Rc<Ident> {
        let fresh: Rc<str> = (2..)
            .map(|k| Rc::from(format!("{}_{}", n.val, k)))
            .find(|c| !self.used.contains(c))
            .unwrap();
        self.used.insert(fresh.clone());
        self.fresh.push((fresh.clone(), n.val.clone()));
        fresh.with_loc(n.loc.clone())
    }
}

fn stmts(list: &mut Stmts, inherited: &Renames, names: &mut Names) {
    let mut renames = inherited.clone();
    let mut declared: HashSet<Rc<str>> = names.globals.clone();
    for s in list.iter_mut() {
        let s = Rc::make_mut(s);
        if let Some(n) = decl_name(s).cloned() {
            if declared.insert(n.val.clone()) {
                // A local of this list's own hides whatever the enclosing list
                // renamed under the same name.
                renames.remove(&n.val);
            } else {
                renames.insert(n.val.clone(), names.fresh(&n));
            }
        }
        let r = &renames;
        match &mut s.val {
            StmtT::Decl(n, ty) => {
                if let Some(m) = r.get(&n.val) {
                    *n = m.clone();
                }
                rename_type_in_place(Rc::make_mut(ty), r);
            }
            StmtT::Let(n, ty, e) => {
                if let Some(m) = r.get(&n.val) {
                    *n = m.clone();
                }
                rename_type_in_place(Rc::make_mut(ty), r);
                rename_expr_in_place(Rc::make_mut(e), r);
            }
            StmtT::DeclStackArray {
                name,
                elem_type,
                size,
            } => {
                if let Some(m) = r.get(&name.val) {
                    *name = m.clone();
                }
                rename_type_in_place(Rc::make_mut(elem_type), r);
                rename_expr_in_place(Rc::make_mut(size), r);
            }
            StmtT::Call(e) | StmtT::Assert(e) => rename_expr_in_place(Rc::make_mut(e), r),
            StmtT::Return(e) => {
                if let Some(e) = e {
                    rename_expr_in_place(Rc::make_mut(e), r);
                }
            }
            StmtT::Assign(a, b) => {
                rename_expr_in_place(Rc::make_mut(a), r);
                rename_expr_in_place(Rc::make_mut(b), r);
            }
            StmtT::If {
                cond,
                then_branch,
                else_branch,
                ensures,
            } => {
                rename_expr_in_place(Rc::make_mut(cond), r);
                exprs(Rc::make_mut(ensures), r);
                stmts(Rc::make_mut(then_branch), r, names);
                stmts(Rc::make_mut(else_branch), r, names);
            }
            StmtT::Match {
                scrutinee,
                branches,
                default_branch,
                ensures,
            } => {
                rename_expr_in_place(Rc::make_mut(scrutinee), r);
                exprs(Rc::make_mut(ensures), r);
                for b in Rc::make_mut(branches) {
                    stmts(Rc::make_mut(&mut Rc::make_mut(b).body), r, names);
                }
                stmts(Rc::make_mut(default_branch), r, names);
            }
            StmtT::While {
                cond,
                inv,
                requires,
                ensures,
                body,
            } => {
                rename_expr_in_place(Rc::make_mut(cond), r);
                exprs(Rc::make_mut(inv), r);
                exprs(Rc::make_mut(requires), r);
                exprs(Rc::make_mut(ensures), r);
                stmts(Rc::make_mut(body), r, names);
            }
            StmtT::GhostStmt(code) => rename_inline_pulse_in_place(Rc::make_mut(code), r),
            StmtT::Label { ensures, .. } => exprs(Rc::make_mut(ensures), r),
            StmtT::GotoBlock { body, ensures, .. } => {
                exprs(Rc::make_mut(ensures), r);
                stmts(Rc::make_mut(body), r, names);
            }
            StmtT::ScopeEnd(n) => {
                if let Some(m) = r.get(&n.val) {
                    *n = m.clone();
                }
            }
            StmtT::Break | StmtT::Continue | StmtT::Goto(_) | StmtT::Error => {}
        }
    }
}

/// Every identifier written in `text`: a new name must not be captured by a
/// quantifier's binder or by raw Pulse either.
fn identifiers(text: &str) -> impl Iterator<Item = Rc<str>> {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
        .map(Rc::from)
}

/// Renames the parameters called like a global, and returns the renaming.
/// Ghost arguments are parameters of the same scope.
fn params(args: &mut [FnArg], ghost_args: &mut [GhostArg], names: &mut Names) -> Renames {
    let mut renames = Renames::new();
    let idents = args.iter_mut().filter_map(|a| a.name.as_mut());
    for n in idents.chain(ghost_args.iter_mut().map(|g| &mut g.name)) {
        if names.globals.contains(&n.val) {
            let fresh = names.fresh(n);
            renames.insert(n.val.clone(), fresh.clone());
            *n = fresh;
        }
    }
    if !renames.is_empty() {
        for a in args {
            rename_type_in_place(Rc::make_mut(&mut a.ty), &renames);
            if let Some(n) = &mut a.cursor_from
                && let Some(m) = renames.get(&n.val)
            {
                *n = m.clone();
            }
        }
        for g in ghost_args {
            rename_type_in_place(Rc::make_mut(&mut g.ty), &renames);
        }
    }
    renames
}

fn hides(args: &[FnArg], ghost_args: &[GhostArg], globals: &HashSet<Rc<str>>) -> bool {
    args.iter()
        .filter_map(|a| a.name.as_ref())
        .chain(ghost_args.iter().map(|g| &g.name))
        .any(|n| globals.contains(&n.val))
}

fn signature(f: &mut FnDecl, names: &mut Names) -> Renames {
    let renames = params(&mut f.args, &mut f.ghost_args, names);
    if !renames.is_empty() {
        rename_type_in_place(Rc::make_mut(&mut f.ret_type), &renames);
        exprs(&mut f.requires, &renames);
        exprs(&mut f.ensures, &renames);
        if let Some(e) = &mut f.decreases {
            rename_expr_in_place(Rc::make_mut(e), &renames);
        }
    }
    renames
}

/// Where a diagnostic about a function may point: its contract can come from
/// a prototype elsewhere.
fn locations(d: &Decl) -> Vec<Location> {
    let mut locs = vec![d.loc.location().clone()];
    let f = match &d.val {
        DeclT::FnDefn(f) => &f.decl,
        DeclT::FnDecl(f) => f,
        _ => return locs,
    };
    let clauses = f.requires.iter().chain(f.ensures.iter());
    locs.extend(clauses.map(|e| e.loc.location().clone()));
    locs.extend(f.args.iter().map(|a| a.ty.loc.location().clone()));
    locs
}

pub fn scope_names(tu: &mut TranslationUnit) {
    let globals: HashSet<Rc<str>> = tu
        .decls
        .iter()
        .filter_map(|d| match &d.val {
            DeclT::GlobalVar(g) => Some(g.name.val.clone()),
            DeclT::LetDecl(l) => Some(l.name.val.clone()),
            _ => None,
        })
        .collect();
    let top_level: HashSet<Rc<str>> = tu
        .decls
        .iter()
        .filter_map(|d| match &d.val {
            DeclT::FnDefn(f) => Some(f.decl.name.val.clone()),
            DeclT::FnDecl(f) => Some(f.name.val.clone()),
            DeclT::GlobalVar(g) => Some(g.name.val.clone()),
            DeclT::LetDecl(l) => Some(l.name.val.clone()),
            _ => None,
        })
        .collect();
    for d in &mut tu.decls {
        let affected = match &d.val {
            DeclT::FnDefn(f) => {
                hides(&f.decl.args, &f.decl.ghost_args, &globals) || has_reuse(&f.body, &globals)
            }
            DeclT::FnDecl(f) => hides(&f.args, &f.ghost_args, &globals),
            DeclT::LetDecl(l) => hides(&l.params, &[], &globals),
            _ => false,
        };
        if !affected {
            continue;
        }
        let mut used = top_level.clone();
        used.extend(identifiers(&d.val.to_string()));
        let mut names = Names {
            globals: globals.clone(),
            used,
            fresh: Vec::new(),
        };
        match &mut d.val {
            DeclT::FnDefn(f) => {
                let renames = signature(&mut f.decl, &mut names);
                stmts(&mut f.body, &renames, &mut names);
            }
            DeclT::FnDecl(f) => {
                signature(f, &mut names);
            }
            DeclT::LetDecl(l) => {
                let renames = params(&mut l.params, &mut [], &mut names);
                rename_type_in_place(Rc::make_mut(&mut l.ret_type), &renames);
                exprs(&mut l.requires, &renames);
                exprs(&mut l.ensures, &renames);
                rename_expr_in_place(Rc::make_mut(&mut l.body), &renames);
            }
            _ => {}
        }
        for function in locations(d) {
            for (name, source) in &names.fresh {
                tu.local_names.push(LocalName {
                    function: function.clone(),
                    name: name.clone(),
                    source: source.clone(),
                });
            }
        }
    }
}
