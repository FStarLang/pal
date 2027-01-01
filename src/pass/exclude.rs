//! The bodies `--only-function` leaves out.
//!
//! Callers of such a function get what they would get if its body were
//! translated. Whether a `_pure` function is a term depends on its body, so
//! that goes through the passes like any other, and the emitter looks at it
//! but does not emit it.

use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

use crate::{
    diag::Diagnostics,
    ir::{Ast, DeclT, StmtT, Stmts, TranslationUnit},
};

/// Turn the definitions of `names` whose body is left out into declarations.
pub fn forget_bodies(tu: &mut TranslationUnit, names: &HashSet<Rc<str>>) {
    let here: HashSet<Rc<str>> = tu
        .excluded_bodies
        .keys()
        .filter(|n| names.contains(*n))
        .cloned()
        .collect();
    take_bodies(tu, |n| here.contains(n));
    tu.excluded_bodies.retain(|n, _| !here.contains(n));
}

/// Turn the definitions that `which` selects into declarations, and return
/// their bodies.
pub fn take_bodies(
    tu: &mut TranslationUnit,
    which: impl Fn(&str) -> bool,
) -> HashMap<Rc<str>, Stmts> {
    let mut bodies = HashMap::new();
    for decl in &mut tu.decls {
        if let DeclT::FnDefn(d) = &decl.val
            && which(&d.decl.name.val)
        {
            bodies.insert(d.decl.name.val.clone(), d.body.clone());
            decl.val = DeclT::FnDecl(d.decl.clone());
        }
    }
    bodies
}

/// Report an error in a body left out as a warning. An error in the
/// function's signature still fails: the declaration is translated. What the
/// passes made of a body with an error says nothing about it, so that body
/// becomes an ill-formed one.
pub fn excuse(diags: &mut Diagnostics, tu: &mut TranslationUnit) {
    for (name, loc) in &tu.excluded_bodies {
        if !diags.excuse(loc) {
            continue;
        }
        for decl in &mut tu.decls {
            if let DeclT::FnDefn(d) = &mut decl.val
                && d.decl.name.val == *name
            {
                let loc = decl.loc.clone();
                d.body = vec![Rc::new(Ast {
                    val: StmtT::Error,
                    loc,
                })];
            }
        }
    }
}
