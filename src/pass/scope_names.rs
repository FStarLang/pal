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

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ir::*;
use crate::pass::merge::{
    rename_expr_in_place, rename_inline_pulse_in_place, rename_type_in_place,
};

type Renames = HashMap<Rc<str>, Rc<Ident>>;

/// The names given to the declarations of each C name around a statement,
/// innermost last.
type Visible = HashMap<Rc<str>, Vec<Rc<Ident>>>;

fn decl_name(stmt: &Stmt) -> Option<&Rc<Ident>> {
    match &stmt.val {
        StmtT::Decl(n, _) | StmtT::Let(n, _, _) => Some(n),
        StmtT::DeclStackArray { name, .. } => Some(name),
        _ => None,
    }
}

fn collect_names(stmts: &Stmts, names: &mut HashSet<Rc<str>>) {
    for s in stmts {
        if let Some(n) = decl_name(s) {
            names.insert(n.val.clone());
        }
        match &s.val {
            StmtT::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_names(then_branch, names);
                collect_names(else_branch, names);
            }
            StmtT::Match {
                branches,
                default_branch,
                ..
            } => {
                for b in branches.iter() {
                    collect_names(&b.body, names);
                }
                collect_names(default_branch, names);
            }
            StmtT::While { body, .. } | StmtT::GotoBlock { body, .. } => collect_names(body, names),
            _ => {}
        }
    }
}

fn has_reuse(list: &Stmts) -> bool {
    let mut seen = HashSet::new();
    list.iter().any(|s| {
        decl_name(s).is_some_and(|n| !seen.insert(n.val.clone()))
            || match &s.val {
                StmtT::If {
                    then_branch,
                    else_branch,
                    ..
                } => has_reuse(then_branch) || has_reuse(else_branch),
                StmtT::Match {
                    branches,
                    default_branch,
                    ..
                } => branches.iter().any(|b| has_reuse(&b.body)) || has_reuse(default_branch),
                StmtT::While { body, .. } | StmtT::GotoBlock { body, .. } => has_reuse(body),
                _ => false,
            }
    })
}

fn exprs(es: &mut Exprs, renames: &Renames) {
    for e in es {
        rename_expr_in_place(Rc::make_mut(e), renames);
    }
}

fn stmts(list: &mut Stmts, inherited: &Renames, outer: &Visible, used: &mut HashSet<Rc<str>>) {
    let mut renames = inherited.clone();
    let mut visible = outer.clone();
    // The names ended by the markers directly before this one: a jump out of
    // several scopes that declare one name ends each, innermost first.
    let mut ended: HashMap<Rc<str>, usize> = HashMap::new();
    let mut declared: HashSet<Rc<str>> = HashSet::new();
    for s in list.iter_mut() {
        let s = Rc::make_mut(s);
        if let StmtT::ScopeEnd(n) = &mut s.val {
            let k = ended.entry(n.val.clone()).or_insert(0);
            *k += 1;
            if let Some(m) = visible
                .get(&n.val)
                .and_then(|v| v.len().checked_sub(*k).map(|i| v[i].clone()))
            {
                *n = m;
            }
            continue;
        }
        ended.clear();
        if let Some(n) = decl_name(s).cloned() {
            let first = declared.insert(n.val.clone());
            if first {
                // A local of this list's own hides whatever the enclosing list
                // renamed under the same name.
                renames.remove(&n.val);
            } else {
                let mut k = 2;
                let fresh: Rc<str> = loop {
                    let c: Rc<str> = format!("{}_{}", n.val, k).into();
                    if !used.contains(&c) {
                        break c;
                    }
                    k += 1;
                };
                used.insert(fresh.clone());
                renames.insert(n.val.clone(), fresh.with_loc(n.loc.clone()));
            }
            let names = visible.entry(n.val.clone()).or_default();
            if !first {
                names.pop();
            }
            names.push(renames.get(&n.val).unwrap_or(&n).clone());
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
                stmts(Rc::make_mut(then_branch), r, &visible, used);
                stmts(Rc::make_mut(else_branch), r, &visible, used);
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
                    stmts(Rc::make_mut(&mut Rc::make_mut(b).body), r, &visible, used);
                }
                stmts(Rc::make_mut(default_branch), r, &visible, used);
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
                stmts(Rc::make_mut(body), r, &visible, used);
            }
            StmtT::GhostStmt(code) => rename_inline_pulse_in_place(Rc::make_mut(code), r),
            StmtT::Label { ensures, .. } => exprs(Rc::make_mut(ensures), r),
            StmtT::GotoBlock { body, ensures, .. } => {
                exprs(Rc::make_mut(ensures), r);
                stmts(Rc::make_mut(body), r, &visible, used);
            }
            StmtT::ScopeEnd(_) | StmtT::Break | StmtT::Continue | StmtT::Goto(_) | StmtT::Error => {
            }
        }
    }
}

pub fn scope_names(tu: &mut TranslationUnit) {
    let globals: HashSet<Rc<str>> = tu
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
        if !matches!(&d.val, DeclT::FnDefn(f) if has_reuse(&f.body)) {
            continue;
        }
        let DeclT::FnDefn(f) = &mut d.val else {
            continue;
        };
        let mut used = globals.clone();
        used.extend(
            f.decl
                .args
                .iter()
                .filter_map(|a| a.name.as_ref().map(|n| n.val.clone())),
        );
        used.extend(f.decl.ghost_args.iter().map(|g| g.name.val.clone()));
        collect_names(&f.body, &mut used);
        stmts(&mut f.body, &HashMap::new(), &HashMap::new(), &mut used);
    }
}
