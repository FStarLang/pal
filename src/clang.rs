use num_bigint::BigInt;

use crate::{
    diag::{Diagnostic, DiagnosticLevel, Diagnostics},
    hauntedc::{
        BlockName, SnippetMap, SpecContext, TargetIntWidths, parse_expr, parse_ghost_arg_binding,
        parse_let_signature, parse_refine_value_binding, parse_type_name, process_inline_pulse,
    },
    ir::*,
    pass::merge::{rename_expr_in_place, rename_inline_pulse_in_place, rename_type_in_place},
    vfs::VFS,
};
use core::slice;
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
    str::FromStr,
};

mod generated {
    use crate::vfs::VFS;
    use std::ops::Deref;
    include!(concat!(env!("OUT_DIR"), "/generated.rs"));
}

unsafe fn str_from_parts<'a>(ptr: *const u8, sz: usize) -> &'a str {
    str::from_utf8(unsafe { slice::from_raw_parts(ptr, sz) }).unwrap()
}

fn ident_name(ident: &Rc<Ident>) -> &str {
    &ident.val
}

/// Decode the `kind` tag used by [`Ctx::set_type_layout`] and
/// [`Ctx::set_field_offset`]: 0 = typedef, 1 = struct, 2 = union.
fn layout_key(kind: u32, name: Rc<str>) -> LayoutKey {
    match kind {
        0 => LayoutKey::Typedef(name),
        1 => LayoutKey::Struct(name),
        _ => LayoutKey::Union(name),
    }
}

pub struct Ctx<'a> {
    vfs: &'a mut dyn VFS,
    input_file_name: String,
    include_paths: Vec<String>,
    include_files: Vec<String>,
    defines: Vec<String>,
    /// The compilation database `-p` names; empty to look for one beside the
    /// source.
    compilation_database: String,
    only_functions: HashSet<String>,
    /// The bodies `--only-function` leaves out of the translation.
    excluded_bodies: Vec<Location>,
    /// The declaration translated next is that of a body just excluded.
    body_excluded: bool,
    interned_strs: HashSet<Rc<str>>,
    translation_unit: TranslationUnit,
    diagnostics: Diagnostics,
    spec_ctx: SpecContext,
    symbols: crate::pass::linkage::UnitSymbols,
    /// What the names of renamed locals mean in the annotation parsed next.
    spec_names: HashMap<Rc<str>, Rc<Ident>>,
}

impl<'a> Ctx<'a> {
    fn new(
        input_file_name: String,
        include_paths: Vec<String>,
        include_files: Vec<String>,
        defines: Vec<String>,
        compilation_database: String,
        only_functions: HashSet<String>,
        vfs: &'a mut dyn VFS,
    ) -> Ctx<'a> {
        let input_fn: &str = &input_file_name;
        let main_file_name: Rc<str> = Rc::from(input_fn);
        Ctx {
            vfs,
            input_file_name,
            include_paths,
            include_files,
            defines,
            compilation_database,
            only_functions,
            excluded_bodies: Vec::new(),
            body_excluded: false,
            interned_strs: HashSet::new(),
            translation_unit: TranslationUnit {
                main_file_names: vec![main_file_name],
                decls: vec![],
                layouts: LayoutTable::new(),
                pointer_size: 8,
                little_endian: true,
                max_align: 16,
                excluded_bodies: Default::default(),
                library_fns: Default::default(),
                global_consts: Default::default(),
                uses_address_spaces: false,
                local_names: Vec::new(),
            },
            diagnostics: Diagnostics::empty(),
            spec_ctx: SpecContext::default(),
            symbols: crate::pass::linkage::UnitSymbols::default(),
            spec_names: HashMap::new(),
        }
    }

    fn get_input_file_name(&self) -> &str {
        &self.input_file_name
    }

    fn get_compilation_database(&self) -> &str {
        &self.compilation_database
    }

    fn get_include_path_count(&self) -> usize {
        self.include_paths.len()
    }

    fn get_include_path(&self, idx: usize) -> &str {
        &self.include_paths[idx]
    }

    fn get_include_file_count(&self) -> usize {
        self.include_files.len()
    }

    fn get_include_file(&self, idx: usize) -> &str {
        &self.include_files[idx]
    }

    fn selects_function_body(&self, name: &str) -> bool {
        self.only_functions.is_empty() || self.only_functions.contains(name)
    }

    /// `--only-function` translates only the declaration of `name`, defined at
    /// `decl` with its body at `body`.
    fn exclude_function_body(&mut self, decl: Rc<SourceInfo>, body: Rc<SourceInfo>, name: &str) {
        self.excluded_bodies.push(body.location().clone());
        self.body_excluded = true;
        self.report_diag(
            decl,
            false,
            &format!("--only-function excludes body of `{name}`; only its external declaration is translated"),
        );
    }

    /// Extra preprocessor defines: a test's own `-D` flags, and how a source
    /// says which memory model it is being translated for. `--palow` defines
    /// `PALOW`, so hand-written Pulse that names predicates only one of the
    /// two models has can be written twice in the one file.
    fn get_define_count(&self) -> usize {
        self.defines.len()
    }

    fn get_define(&self, idx: usize) -> &str {
        &self.defines[idx]
    }

    fn set_target_int_widths(&mut self, widths: TargetIntWidths) {
        self.spec_ctx.widths = widths;
    }

    /// The declarations of the enclosing function visible at the next
    /// specification: this starts the list over, and the `add_block_*`
    /// functions extend it.
    fn clear_block_names(&mut self) {
        self.spec_ctx.block_tags.clear();
        self.spec_ctx.block_names.clear();
    }

    fn add_block_tag(&mut self, name: &str, ty: Rc<Type>) {
        self.spec_ctx.block_tags.insert(name.into(), ty);
    }

    fn add_block_typedef(&mut self, name: &str, ty: Rc<Type>) {
        self.spec_ctx
            .block_names
            .insert(name.into(), BlockName::Typedef(ty));
    }

    fn add_block_object(&mut self, name: &str) {
        self.spec_ctx
            .block_names
            .insert(name.into(), BlockName::Object);
    }

    fn add_block_enumerator(&mut self, name: &str) {
        self.spec_ctx
            .block_names
            .insert(name.into(), BlockName::Enumerator);
    }

    fn set_pointer_size(&mut self, size: u64) {
        self.translation_unit.pointer_size = size;
    }

    fn set_little_endian(&mut self, little_endian: bool) {
        self.translation_unit.little_endian = little_endian;
    }

    fn set_max_align(&mut self, align: u64) {
        self.translation_unit.max_align = align;
    }

    fn set_uses_address_spaces(&mut self) {
        self.translation_unit.uses_address_spaces = true;
    }

    /// Record the clang-computed size and alignment (in bytes) of a named C
    /// type. `kind` is 0 for typedefs, 1 for structs and 2 for unions; it must
    /// match the [`LayoutKey`] the emitter will look the type up under.
    fn set_type_layout(&mut self, kind: u32, name: &str, size: u64, align: u64) {
        let key = layout_key(kind, self.intern_str(name));
        let entry = self.translation_unit.layouts.entry(key).or_default();
        entry.size = size;
        entry.align = align;
    }

    /// Record the clang-computed byte offset of `field` within the named type
    /// `name`. See [`Ctx::set_type_layout`] for the `kind` encoding.
    fn set_field_offset(&mut self, kind: u32, name: &str, field: &str, offset: u64) {
        let field = self.intern_str(field);
        let key = layout_key(kind, self.intern_str(name));
        let entry = self.translation_unit.layouts.entry(key).or_default();
        entry.field_offsets.push((field, offset));
    }

    /// Record the clang-computed *bit* offset of bit-field `field` within the
    /// named type `name`. See [`Ctx::set_type_layout`] for the `kind` encoding.
    fn set_field_bit_offset(&mut self, kind: u32, name: &str, field: &str, offset: u64) {
        let field = self.intern_str(field);
        let key = layout_key(kind, self.intern_str(name));
        let entry = self.translation_unit.layouts.entry(key).or_default();
        entry.field_bit_offsets.push((field, offset));
    }

    fn set_linkage_context(&mut self, context: &str) {
        self.symbols.context.push_str(context);
        self.symbols.context.push('\n');
    }

    fn add_c_symbol(
        &mut self,
        name: &str,
        kind: u32,
        signature: &str,
        internal: bool,
        definition: bool,
        inline: bool,
        ignored: bool,
        admitted: bool,
        loc: Rc<SourceInfo>,
    ) {
        self.symbols.symbols.push(crate::pass::linkage::CSymbol {
            name: Rc::from(name),
            kind,
            signature: signature.to_owned(),
            internal,
            definition,
            inline,
            ignored,
            admitted,
            loc,
        });
    }

    fn mk_symbol_ident(&mut self, name: &str, internal: bool, loc: Rc<SourceInfo>) -> Rc<Ident> {
        if internal && !self.symbols.identity.prefix.is_empty() {
            self.mk_ident(&format!("{}{name}", self.symbols.identity.prefix), loc)
        } else {
            self.mk_ident(name, loc)
        }
    }

    /// Whether PAL's own declarations, such as `_let`, define `name`.
    fn declares_name(&self, name: &str) -> bool {
        self.translation_unit
            .decls
            .iter()
            .any(|d| matches!(&d.val, DeclT::LetDecl(l) if &*l.name.val == name))
    }

    fn record_local_name(&mut self, function: Rc<SourceInfo>, source: &str, name: &str) {
        self.translation_unit.local_names.push(LocalName {
            function: function.location().clone(),
            name: Rc::from(name),
            source: Rc::from(source),
        });
    }

    fn clear_spec_names(&mut self) {
        self.spec_names.clear();
    }

    fn add_spec_name(&mut self, source: &str, name: &str, block_object: bool, loc: Rc<SourceInfo>) {
        let ident = self.mk_symbol_ident(name, block_object, loc);
        self.spec_names.insert(Rc::from(source), ident);
    }

    fn intern_str(&mut self, s: &str) -> Rc<str> {
        match self.interned_strs.get(s) {
            Some(s) => s.clone(),
            None => {
                let s: Rc<str> = Rc::from(s);
                self.interned_strs.insert(s.clone());
                s
            }
        }
    }

    fn mk_ident(&mut self, name: &str, loc: Rc<SourceInfo>) -> Rc<Ident> {
        Rc::new(Ast {
            val: self.intern_str(name),
            loc: loc,
        })
    }

    fn add_fn_decl(&mut self, builder: DeclBuilder) {
        if std::mem::take(&mut self.body_excluded) {
            self.translation_unit
                .excluded_bodies
                .insert(builder.name.val.clone());
        }
        if builder.c_library {
            self.translation_unit
                .library_fns
                .insert(builder.name.val.clone());
        }
        self.translation_unit.decls.push(Ast {
            loc: builder.loc,
            val: DeclT::FnDecl(FnDecl {
                name: builder.name,
                ret_type: builder.ret_type.unwrap(),
                args: builder.args,
                ghost_args: builder.ghost_args,
                requires: builder.requires,
                ensures: builder.ensures,
                is_pure: builder.is_pure,
                is_rec: builder.is_rec,
                is_total: builder.is_total,
                adopts_signature: builder.adopts_signature,
                decreases: builder.decreases,
            }),
        })
    }

    fn add_fn_defn(&mut self, builder: DeclBuilder, body: Vec<Rc<Stmt>>) {
        self.translation_unit.decls.push(Ast {
            loc: builder.loc,
            val: DeclT::FnDefn(FnDefn {
                decl: FnDecl {
                    name: builder.name,
                    ret_type: builder.ret_type.unwrap(),
                    args: builder.args,
                    ghost_args: builder.ghost_args,
                    requires: builder.requires,
                    ensures: builder.ensures,
                    is_pure: builder.is_pure,
                    is_rec: builder.is_rec,
                    is_total: builder.is_total,
                    adopts_signature: builder.adopts_signature,
                    decreases: builder.decreases,
                },
                body: body,
            }),
        })
    }

    fn add_typedef(
        &mut self,
        loc: Rc<SourceInfo>,
        name: Rc<Ident>,
        body: Rc<Type>,
        is_pointer_view: bool,
    ) {
        self.translation_unit.decls.push(Ast {
            loc,
            val: DeclT::Typedef(TypeDefn {
                name,
                body,
                is_pointer_view,
            }),
        })
    }

    fn add_struct(&mut self, builder: DeclBuilder) {
        self.translation_unit.decls.push(Ast {
            loc: builder.loc,
            val: DeclT::StructDefn(StructDefn {
                name: builder.name,
                refines: builder.refines.unwrap(),
                fields: builder.fields,
                eager_unfold_pred: builder.eager_unfold_pred,
                const_pointees: builder.field_consts,
                owning: builder.owning,
            }),
        })
    }

    fn add_struct_decl(&mut self, loc: Rc<SourceInfo>, name: Rc<Ident>) {
        self.translation_unit.decls.push(Ast {
            loc,
            val: DeclT::StructDecl(name),
        })
    }

    fn add_union(&mut self, builder: DeclBuilder) {
        self.translation_unit.decls.push(Ast {
            loc: builder.loc,
            val: DeclT::UnionDefn(UnionDefn {
                name: builder.name,
                fields: builder.fields,
                overlay: builder.overlay,
                owning: builder.owning,
                const_pointees: builder.field_consts,
            }),
        })
    }

    fn add_global_var(
        &mut self,
        loc: Rc<SourceInfo>,
        name: Rc<Ident>,
        ty: Rc<Type>,
        init: Option<Rc<Expr>>,
        is_pure: bool,
        is_extern: bool,
        opaque_to_smt: bool,
        is_enum_constant: bool,
    ) {
        self.translation_unit.decls.push(Ast {
            loc,
            val: DeclT::GlobalVar(GlobalVar {
                name,
                ty,
                init,
                is_pure,
                is_extern,
                opaque_to_smt,
                is_enum_constant,
            }),
        })
    }

    fn global_const(&mut self, mask: u32) {
        if let Some(DeclT::GlobalVar(gv)) = self.translation_unit.decls.last().map(|d| &d.val) {
            let name = gv.name.val.clone();
            self.translation_unit.global_consts.insert(name, mask);
        }
    }

    fn add_include(
        &mut self,
        loc: Rc<SourceInfo>,
        module_name: &str,
        idx: u32,
        snippets: &SnippetMap,
    ) {
        match snippets.snippets.get(&idx) {
            Some(code) => {
                let pulse_code = process_inline_pulse(
                    &mut self.diagnostics,
                    &loc,
                    code,
                    snippets,
                    &self.spec_ctx,
                );
                let module_name: Rc<str> = Rc::from(module_name);
                self.translation_unit.decls.push(Ast {
                    loc,
                    val: DeclT::IncludeDecl(IncludeDecl {
                        module_name,
                        code: pulse_code,
                    }),
                })
            }
            None => self.report_diag(loc, true, "internal error: invalid inline_pulse encoding"),
        }
    }

    fn add_let_decl(
        &mut self,
        loc: Rc<SourceInfo>,
        is_rec: bool,
        sig_idx: u32,
        body_idx: u32,
        snippets: &SnippetMap,
    ) {
        self.add_let_decl_inner(loc, is_rec, false, sig_idx, body_idx, snippets);
    }

    fn add_letimpure_decl(
        &mut self,
        loc: Rc<SourceInfo>,
        sig_idx: u32,
        body_idx: u32,
        snippets: &SnippetMap,
    ) {
        self.add_let_decl_inner(loc, false, true, sig_idx, body_idx, snippets);
    }

    fn add_let_decl_inner(
        &mut self,
        loc: Rc<SourceInfo>,
        is_rec: bool,
        is_impure: bool,
        sig_idx: u32,
        body_idx: u32,
        snippets: &SnippetMap,
    ) {
        let sig_code = match snippets.snippets.get(&sig_idx) {
            Some(code) => code,
            None => {
                self.report_diag(loc, true, "internal error: invalid _let signature encoding");
                return;
            }
        };
        let body_code = match snippets.snippets.get(&body_idx) {
            Some(code) => code,
            None => {
                self.report_diag(loc, true, "internal error: invalid _let body encoding");
                return;
            }
        };

        let (name, ret_type, params, requires, ensures) = match parse_let_signature(
            &mut self.diagnostics,
            &loc,
            sig_code,
            snippets,
            &self.spec_ctx,
        ) {
            Some(result) => result,
            None => return,
        };

        let body = parse_expr(
            &mut self.diagnostics,
            &loc,
            body_code,
            snippets,
            &self.spec_ctx,
        );

        self.translation_unit.decls.push(Ast {
            loc,
            val: DeclT::LetDecl(LetDecl {
                name,
                is_rec,
                is_impure,
                ret_type,
                params,
                requires,
                ensures,
                body,
            }),
        });
    }

    fn add_type_decl(
        &mut self,
        loc: Rc<SourceInfo>,
        name_idx: u32,
        body_idx: u32,
        snippets: &SnippetMap,
    ) {
        let name_code = match snippets.snippets.get(&name_idx) {
            Some(code) => code,
            None => {
                self.report_diag(loc, true, "internal error: invalid _type name encoding");
                return;
            }
        };
        let body_code = match snippets.snippets.get(&body_idx) {
            Some(code) => code,
            None => {
                self.report_diag(loc, true, "internal error: invalid _type body encoding");
                return;
            }
        };

        let name = match parse_type_name(&mut self.diagnostics, &loc, name_code) {
            Some(name) => name,
            None => return,
        };

        let code = process_inline_pulse(
            &mut self.diagnostics,
            &loc,
            body_code,
            snippets,
            &self.spec_ctx,
        );

        self.translation_unit.decls.push(Ast {
            loc,
            val: DeclT::OpaqueTypeDecl(OpaqueTypeDecl { name, code }),
        });
    }

    fn mk_ghost_stmt(&mut self, loc: Rc<SourceInfo>, idx: u32, snippets: &SnippetMap) -> Rc<Stmt> {
        match snippets.snippets.get(&idx) {
            Some(code) => {
                let mut pulse_code = process_inline_pulse(
                    &mut self.diagnostics,
                    &loc,
                    code,
                    snippets,
                    &self.spec_ctx,
                );
                if !self.spec_names.is_empty() {
                    rename_inline_pulse_in_place(&mut pulse_code, &self.spec_names);
                }
                mk_ast(loc, StmtT::GhostStmt(Rc::new(pulse_code)))
            }
            None => {
                self.report_diag(loc.clone(), true, "internal error: invalid code snippet");
                mk_ast(loc, StmtT::Error)
            }
        }
    }

    fn mk_ghost_seq(
        &mut self,
        loc: Rc<SourceInfo>,
        idx: u32,
        snippets: &SnippetMap,
        value: Rc<Expr>,
    ) -> Rc<Expr> {
        match &self.mk_ghost_stmt(loc.clone(), idx, snippets).val {
            StmtT::GhostStmt(code) => mk_ast(loc, ExprT::GhostSeq(code.clone(), value)),
            _ => value,
        }
    }

    fn parse_ghost_arg(
        &mut self,
        builder: &mut DeclBuilder,
        loc: Rc<SourceInfo>,
        idx: u32,
        snippets: &SnippetMap,
    ) {
        match snippets.snippets.get(&idx) {
            Some(code) => {
                if let Some((name, ty)) =
                    parse_ghost_arg_binding(&mut self.diagnostics, &loc, code, &self.spec_ctx)
                {
                    builder.ghost_arg(name, ty);
                }
            }
            None => {
                self.report_diag(loc, true, "internal error: invalid ghost_arg encoding");
            }
        }
    }

    fn parse_rvalue(&mut self, loc: Rc<SourceInfo>, idx: u32, snippets: &SnippetMap) -> Rc<Expr> {
        match snippets.snippets.get(&idx) {
            Some(code) => {
                let mut expr =
                    parse_expr(&mut self.diagnostics, &loc, code, snippets, &self.spec_ctx);
                if !self.spec_names.is_empty() {
                    rename_expr_in_place(Rc::make_mut(&mut expr), &self.spec_names);
                }
                expr
            }
            None => {
                self.report_diag(loc.clone(), true, "internal error: invalid code snippet");
                ExprT::Error(TypeT::Error.with_loc(loc.clone())).with_loc(loc)
            }
        }
    }

    fn mk_type_refine_value(
        &mut self,
        loc: Rc<SourceInfo>,
        ty: Rc<Type>,
        binding_idx: u32,
        pred_idx: u32,
        snippets: &SnippetMap,
    ) -> Rc<Type> {
        let (Some(binding_code), Some(pred_code)) = (
            snippets.snippets.get(&binding_idx),
            snippets.snippets.get(&pred_idx),
        ) else {
            self.report_diag(loc.clone(), true, "internal error: invalid code snippet");
            return TypeT::Error.with_loc(loc);
        };
        let Some((binding_name, binding_type)) =
            parse_refine_value_binding(&mut self.diagnostics, &loc, binding_code, &self.spec_ctx)
        else {
            return TypeT::Error.with_loc(loc);
        };
        let pred = parse_expr(
            &mut self.diagnostics,
            &loc,
            pred_code,
            snippets,
            &self.spec_ctx,
        );
        let mut ty = TypeT::RefineValue(ty, binding_name, binding_type, pred).with_loc(loc);
        if !self.spec_names.is_empty() {
            rename_type_in_place(Rc::make_mut(&mut ty), &self.spec_names);
        }
        ty
    }

    fn report_diag(&mut self, loc: Rc<SourceInfo>, is_err: bool, msg: &str) {
        self.diagnostics.report(Diagnostic {
            loc: (match &*loc {
                SourceInfo::Original(loc) => loc.clone(),
                _ => panic!(),
            }),
            level: (if is_err {
                DiagnosticLevel::Error
            } else {
                DiagnosticLevel::Warning
            }),
            msg: msg.into(),
        })
    }
}

impl<'a> VFS for Ctx<'a> {
    fn read_vfs_file(&mut self, file_name: &str) -> crate::vfs::VFSResult {
        self.vfs.read_vfs_file(file_name)
    }
}

struct DeclBuilder {
    name: Rc<Ident>,
    loc: Rc<SourceInfo>,
    ret_type: Option<Rc<Type>>,
    args: Vec<FnArg>,
    ghost_args: Vec<GhostArg>,
    fields: Vec<Field>,
    refines: Option<Rc<Type>>,
    requires: Vec<Rc<Expr>>,
    ensures: Vec<Rc<Expr>>,
    is_pure: bool,
    is_rec: bool,
    is_total: bool,
    adopts_signature: bool,
    decreases: Option<Rc<Expr>>,
    eager_unfold_pred: bool,
    field_consts: Vec<(Rc<str>, u32)>,
    overlay: bool,
    owning: Vec<Rc<Ident>>,
    c_library: bool,
}

impl DeclBuilder {
    fn new(loc: Rc<SourceInfo>, name: Rc<Ident>) -> DeclBuilder {
        DeclBuilder {
            name,
            loc,
            ret_type: None,
            args: vec![],
            ghost_args: vec![],
            fields: vec![],
            refines: None,
            requires: vec![],
            ensures: vec![],
            is_pure: false,
            is_rec: false,
            is_total: false,
            adopts_signature: false,
            decreases: None,
            eager_unfold_pred: false,
            field_consts: vec![],
            overlay: false,
            owning: vec![],
            c_library: false,
        }
    }

    fn return_type(&mut self, ret_type: Rc<Type>) {
        self.ret_type = Some(ret_type);
    }

    fn arg(&mut self, name: Rc<Ident>, ty: Rc<Type>, mode: ParamMode) {
        self.args.push(FnArg {
            name: Some(name),
            ty,
            mode,
            const_pointees: 0,
            cursor_from: None,
            c_mutable: false,
        })
    }
    fn arg_anon(&mut self, ty: Rc<Type>, mode: ParamMode) {
        // Give the parameter the same synthesized name the emitter would print
        // for it, so that the environment and the generated Pulse agree. An
        // unregistered name resolves as an lvalue and picks up a spurious
        // dereference in the generated `requires`/`ensures` (see Env::push_arg).
        let name = Rc::<str>::from(format!("_unnamed{}", self.args.len())).with_loc(ty.loc.clone());
        self.args.push(FnArg {
            name: Some(name),
            ty,
            mode,
            const_pointees: 0,
            cursor_from: None,
            c_mutable: false,
        })
    }

    fn cursor_from(&mut self, seed: Rc<Ident>) {
        if let Some(a) = self.args.last_mut() {
            a.cursor_from = Some(seed);
        }
    }

    fn c_mutable(&mut self) {
        if let Some(a) = self.args.last_mut() {
            a.c_mutable = true;
        }
    }

    fn field_const(&mut self, mask: u32) {
        if let Some(f) = self.fields.last() {
            self.field_consts.push((f.val.name().val.clone(), mask));
        }
    }

    fn arg_const(&mut self, mask: u32) {
        if let Some(a) = self.args.last_mut() {
            a.const_pointees = mask;
        }
    }

    fn c_library(&mut self) {
        self.c_library = true;
    }

    fn field(&mut self, name: Rc<Ident>, ty: Rc<Type>) {
        let loc = name.loc.clone();
        self.fields.push(Ast {
            loc,
            val: FieldT::Plain {
                name: (*name).clone(),
                ty,
            },
        })
    }

    fn field_bitfield(&mut self, name: Rc<Ident>, ty: Rc<Type>, width: u32) {
        let loc = name.loc.clone();
        self.fields.push(Ast {
            loc,
            val: FieldT::BitField {
                name: (*name).clone(),
                ty,
                width,
            },
        })
    }

    fn refines(&mut self, ty: Rc<Type>) {
        self.refines = Some(ty);
    }

    fn requires(&mut self, p: Rc<Expr>) {
        self.requires.push(p)
    }
    fn ensures(&mut self, p: Rc<Expr>) {
        self.ensures.push(p)
    }
    fn set_pure(&mut self) {
        self.is_pure = true;
    }
    fn set_rec(&mut self) {
        self.is_rec = true;
    }
    fn set_total(&mut self) {
        self.is_total = true;
    }
    fn set_adopts_signature(&mut self) {
        self.adopts_signature = true;
    }
    fn set_eager_unfold_pred(&mut self) {
        self.eager_unfold_pred = true;
    }
    fn set_overlay(&mut self) {
        self.overlay = true;
    }
    fn set_owning(&mut self, field: Rc<Ident>) {
        self.owning.push(field);
    }
    fn decreases(&mut self, p: Rc<Expr>) {
        self.decreases = Some(p);
    }
    fn ghost_arg(&mut self, name: Rc<Ident>, ty: Rc<Type>) {
        self.ghost_args.push(GhostArg { name, ty })
    }
}

struct InlineCodeBuilder(InlineCode);

impl InlineCodeBuilder {
    fn new() -> InlineCodeBuilder {
        InlineCodeBuilder(InlineCode { tokens: vec![] })
    }
    fn push_token(&mut self, before: &'static str, loc: Rc<SourceInfo>, tok: &str, pulse: &str) {
        self.0.tokens.push(CodeToken {
            before: before,
            text: Ast {
                val: Rc::from(tok),
                loc: loc,
            },
            pulse: (pulse != tok).then(|| Rc::from(pulse)),
        })
    }
    fn insert_into_map(self, idx: u32, snippets: &mut SnippetMap) {
        snippets.snippets.insert(idx, self.0);
    }
}

fn mk_original_location(
    file_name: Rc<str>,
    start_line: u32,
    start_char: u32,
    end_line: u32,
    end_char: u32,
) -> Rc<SourceInfo> {
    Rc::new(SourceInfo::Original(Location {
        file_name: file_name,
        range: Range {
            start: Position {
                line: start_line,
                character: start_char,
            },
            end: Position {
                line: end_line,
                character: end_char,
            },
        },
    }))
}
fn mk_fallback_sourceinfo(loc: &Rc<SourceInfo>) -> Rc<SourceInfo> {
    match &**loc {
        SourceInfo::Original(location) => Rc::new(SourceInfo::Fallback(location.clone())),
        SourceInfo::Fallback(_) => loc.clone(),
    }
}

fn mk_ast<T>(loc: Rc<SourceInfo>, val: T) -> Rc<Ast<T>> {
    Rc::new(Ast { val: val, loc: loc })
}

fn mk_void_type(loc: Rc<SourceInfo>) -> Rc<Type> {
    mk_ast(loc, TypeT::Void)
}
fn mk_bool_type(loc: Rc<SourceInfo>) -> Rc<Type> {
    mk_ast(loc, TypeT::Bool)
}
fn mk_int_type(loc: Rc<SourceInfo>, signed: bool, width: u32) -> Rc<Type> {
    mk_ast(
        loc,
        TypeT::Int {
            signed: signed,
            width: width,
        },
    )
}
fn mk_float_type(loc: Rc<SourceInfo>, width: u32) -> Rc<Type> {
    mk_ast(loc, TypeT::Float { width })
}
fn mk_sizet(loc: Rc<SourceInfo>) -> Rc<Type> {
    mk_ast(loc, TypeT::SizeT)
}
fn mk_pointer_unknown(loc: Rc<SourceInfo>, to: Rc<Type>) -> Rc<Type> {
    mk_ast(loc, TypeT::Pointer(to, PointerKind::Unknown))
}
fn mk_pointer_array(loc: Rc<SourceInfo>, to: Rc<Type>) -> Rc<Type> {
    mk_ast(loc, TypeT::Pointer(to, PointerKind::Array))
}
fn mk_fixed_array_type(loc: Rc<SourceInfo>, elem_ty: Rc<Type>, length: u64) -> Rc<Type> {
    mk_ast(loc, TypeT::FixedArray(elem_ty, length))
}
fn mk_flex_array_type(loc: Rc<SourceInfo>, elem_ty: Rc<Type>) -> Rc<Type> {
    mk_ast(loc, TypeT::FlexArray(elem_ty))
}
fn mk_type_fnptr(loc: Rc<SourceInfo>, args: Vec<Rc<Type>>, ret: Rc<Type>) -> Rc<Type> {
    mk_ast(loc, TypeT::FnPtr { args, ret })
}
fn mk_type_struct(loc: Rc<SourceInfo>, n: Rc<Ident>) -> Rc<Type> {
    mk_ast(loc, TypeT::TypeRef(TypeRefKind::Struct(n)))
}
fn mk_type_union(loc: Rc<SourceInfo>, n: Rc<Ident>) -> Rc<Type> {
    mk_ast(loc, TypeT::TypeRef(TypeRefKind::Union(n)))
}
fn mk_type_typedef(loc: Rc<SourceInfo>, n: Rc<Ident>) -> Rc<Type> {
    mk_ast(loc, TypeT::TypeRef(TypeRefKind::Typedef(n)))
}
fn mk_type_refine(loc: Rc<SourceInfo>, ty: Rc<Type>, p: Rc<Expr>) -> Rc<Type> {
    TypeT::Refine(ty, p).with_loc(loc)
}
fn mk_type_refine_always(loc: Rc<SourceInfo>, ty: Rc<Type>, p: Rc<Expr>) -> Rc<Type> {
    TypeT::RefineAlways(ty, p).with_loc(loc)
}
fn mk_type_refine_uninit(loc: Rc<SourceInfo>, ty: Rc<Type>, p: Rc<Expr>) -> Rc<Type> {
    TypeT::RefineUninit(ty, p).with_loc(loc)
}
fn mk_type_plain(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Type> {
    TypeT::Plain(ty).with_loc(loc)
}
fn mk_type_nullable(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Type> {
    TypeT::Nullable(ty).with_loc(loc)
}
fn mk_type_overread(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Type> {
    if !matches!(ty.val, TypeT::Pointer(..)) {
        eprintln!("warning: _pal_overread on non-pointer type: {}", ty);
        return ty;
    }
    TypeT::Overread(ty).with_loc(loc)
}
/// `_array`, `_arrayptr` and `_core_ref` classify the pointer itself, and the
/// order in which the annotations are written must not matter: `_arrayptr
/// _plain T *p` reaches the pointer under the `_plain` (or `_nullable`, or a
/// refinement) that the other order would have put outside it.
fn under_wrappers(ty: &Rc<Type>, f: &dyn Fn(&Rc<Type>) -> Option<Rc<Type>>) -> Option<Rc<Type>> {
    let rewrap = |t: TypeT| Some(t.with_loc(ty.loc.clone()));
    match &ty.val {
        TypeT::Plain(t) => rewrap(TypeT::Plain(under_wrappers(t, f)?)),
        TypeT::Nullable(t) => rewrap(TypeT::Nullable(under_wrappers(t, f)?)),
        TypeT::Overread(t) => rewrap(TypeT::Overread(under_wrappers(t, f)?)),
        TypeT::Refine(t, e) => rewrap(TypeT::Refine(under_wrappers(t, f)?, e.clone())),
        TypeT::RefineAlways(t, e) => rewrap(TypeT::RefineAlways(under_wrappers(t, f)?, e.clone())),
        TypeT::RefineUninit(t, e) => rewrap(TypeT::RefineUninit(under_wrappers(t, f)?, e.clone())),
        TypeT::RefineValue(t, n, bt, e) => rewrap(TypeT::RefineValue(
            under_wrappers(t, f)?,
            n.clone(),
            bt.clone(),
            e.clone(),
        )),
        _ => f(ty),
    }
}
fn mk_type_array(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Type> {
    if !matches!(ty.val, TypeT::Pointer(..))
        && let Some(t) = under_wrappers(&ty, &|t| match &t.val {
            TypeT::Pointer(_, PointerKind::Unknown) => Some(mk_type_array(loc.clone(), t.clone())),
            _ => None,
        })
    {
        return t;
    }
    match &ty.val {
        TypeT::Pointer(elem, PointerKind::Unknown) => {
            TypeT::Pointer(array_elem(elem), PointerKind::Array).with_loc(loc)
        }
        _ => {
            eprintln!("warning: _array on non-pointer type: {}", ty);
            ty
        }
    }
}
fn mk_type_arrayptr(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Type> {
    if !matches!(ty.val, TypeT::Pointer(..))
        && let Some(t) = under_wrappers(&ty, &|t| match &t.val {
            TypeT::Pointer(_, PointerKind::Unknown) => {
                Some(mk_type_arrayptr(loc.clone(), t.clone()))
            }
            _ => None,
        })
    {
        return t;
    }
    match &ty.val {
        TypeT::Pointer(elem, PointerKind::Unknown) => {
            TypeT::Pointer(array_elem(elem), PointerKind::ArrayPtr).with_loc(loc)
        }
        _ => {
            eprintln!("warning: _arrayptr on non-pointer type: {}", ty);
            ty
        }
    }
}
fn mk_type_core_ref(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Type> {
    if !matches!(ty.val, TypeT::Pointer(..))
        && let Some(t) = under_wrappers(&ty, &|t| match &t.val {
            TypeT::Pointer(_, PointerKind::Unknown) => {
                Some(mk_type_core_ref(loc.clone(), t.clone()))
            }
            _ => None,
        })
    {
        return t;
    }
    match &ty.val {
        TypeT::Pointer(elem, PointerKind::Unknown) => {
            TypeT::Pointer(elem.clone(), PointerKind::Core).with_loc(loc)
        }
        _ => {
            eprintln!("warning: _core_ref on non-pointer type: {}", ty);
            ty
        }
    }
}
fn mk_type_err(loc: Rc<SourceInfo>) -> Rc<Type> {
    mk_ast(loc, TypeT::Error)
}

fn mk_bigint(s: &str) -> Rc<BigInt> {
    Rc::from(BigInt::from_str(s).unwrap())
}

fn mk_bool_lit(loc: Rc<SourceInfo>, val: bool) -> Rc<Expr> {
    mk_ast(loc, ExprT::BoolLit(val))
}
fn mk_int_lit(loc: Rc<SourceInfo>, val: Rc<BigInt>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::IntLit(val, ty))
}
fn mk_float_lit(loc: Rc<SourceInfo>, val: Rc<str>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::FloatLit(val, ty))
}
fn mk_rvalue_lvalue(loc: Rc<SourceInfo>, lval: Rc<Expr>) -> Rc<Expr> {
    // With unified Expr, lvalue-to-rvalue is identity
    let _ = loc;
    lval
}
fn mk_rvalue_cast(loc: Rc<SourceInfo>, val: Rc<Expr>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Cast(val, ty))
}
fn mk_rvalue_unop(loc: Rc<SourceInfo>, op: UnOp, arg: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::UnOp(op, arg))
}
fn mk_rvalue_binop(loc: Rc<SourceInfo>, op: BinOp, lhs: Rc<Expr>, rhs: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::BinOp(op, lhs, rhs))
}
fn mk_rvalue_ref(loc: Rc<SourceInfo>, lval: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Ref(lval))
}
fn mk_rvalue_fncall(loc: Rc<SourceInfo>, f: Rc<Ident>, args: Vec<Rc<Expr>>) -> Rc<Expr> {
    ExprT::FnCall(f, args).with_loc(loc)
}
fn mk_rvalue_fnref(loc: Rc<SourceInfo>, f: Rc<Ident>) -> Rc<Expr> {
    ExprT::FnRef(f).with_loc(loc)
}
fn mk_rvalue_fnptr_call(loc: Rc<SourceInfo>, f: Rc<Expr>, args: Vec<Rc<Expr>>) -> Rc<Expr> {
    ExprT::FnPtrCall(f, args).with_loc(loc)
}
fn mk_cast(loc: Rc<SourceInfo>, val: Rc<Expr>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Cast(val, ty))
}
fn mk_container_of(
    loc: Rc<SourceInfo>,
    ptr: Rc<Expr>,
    struct_ty: Rc<Type>,
    field: Rc<Ident>,
) -> Rc<Expr> {
    mk_ast(loc, ExprT::ContainerOf(ptr, struct_ty, field))
}
fn mk_rvalue_err(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Error(ty))
}
fn mk_malloc(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Malloc(ty))
}
fn mk_malloc_array(loc: Rc<SourceInfo>, ty: Rc<Type>, count: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::MallocArray(ty, count))
}
fn mk_calloc(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Calloc(ty))
}
fn mk_calloc_array(loc: Rc<SourceInfo>, ty: Rc<Type>, count: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::CallocArray(ty, count))
}
fn mk_malloc_flex(loc: Rc<SourceInfo>, ty: Rc<Type>, count: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::MallocFlex(ty, count))
}
fn mk_calloc_flex(loc: Rc<SourceInfo>, ty: Rc<Type>, count: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::CallocFlex(ty, count))
}
fn mk_memset(
    loc: Rc<SourceInfo>,
    ty: Rc<Type>,
    ptr: Rc<Expr>,
    value: Rc<Expr>,
    count: Rc<Expr>,
) -> Rc<Expr> {
    mk_ast(loc, ExprT::Memset(ty, ptr, value, count))
}
fn mk_memset_zero(loc: Rc<SourceInfo>, ty: Rc<Type>, ptr: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::MemsetZero(ty, ptr))
}
fn mk_memset_fill(loc: Rc<SourceInfo>, ty: Rc<Type>, ptr: Rc<Expr>, fill: u32) -> Rc<Expr> {
    mk_ast(loc, ExprT::MemsetFill(ty, ptr, fill as u8))
}
fn mk_free(loc: Rc<SourceInfo>, val: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Free(val))
}
fn mk_pre_incr(loc: Rc<SourceInfo>, val: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::PreIncr(val))
}
fn mk_post_incr(loc: Rc<SourceInfo>, val: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::PostIncr(val))
}
fn mk_pre_decr(loc: Rc<SourceInfo>, val: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::PreDecr(val))
}
fn mk_post_decr(loc: Rc<SourceInfo>, val: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::PostDecr(val))
}
fn mk_cond(
    loc: Rc<SourceInfo>,
    cond: Rc<Expr>,
    then_expr: Rc<Expr>,
    else_expr: Rc<Expr>,
) -> Rc<Expr> {
    mk_ast(loc, ExprT::Cond(cond, then_expr, else_expr))
}
fn mk_live(loc: Rc<SourceInfo>, val: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Live(val))
}
fn mk_assign_expr(loc: Rc<SourceInfo>, lhs: Rc<Expr>, rhs: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::AssignExpr(lhs, rhs))
}
fn mk_sizeof(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::SizeOf(ty))
}
fn mk_alignof(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::AlignOf(ty))
}

pub struct StructInitBuilder {
    loc: Rc<SourceInfo>,
    name: Rc<Ident>,
    fields: Vec<(Rc<Ident>, Rc<Expr>)>,
}

impl StructInitBuilder {
    fn new(loc: Rc<SourceInfo>, name: Rc<Ident>) -> StructInitBuilder {
        StructInitBuilder {
            loc,
            name,
            fields: vec![],
        }
    }

    fn field(&mut self, name: Rc<Ident>, val: Rc<Expr>) {
        self.fields.push((name, val));
    }

    fn build(self) -> Rc<Expr> {
        ExprT::StructInit(self.name, self.fields).with_loc(self.loc)
    }
}

fn mk_union_init(loc: Rc<SourceInfo>, name: Rc<Ident>, fld: Rc<Ident>, val: Rc<Expr>) -> Rc<Expr> {
    ExprT::UnionInit(name, fld, val).with_loc(loc)
}

fn mk_array_init(
    loc: Rc<SourceInfo>,
    elem_ty: Rc<Type>,
    elems: Vec<Rc<Expr>>,
    is_static: bool,
) -> Rc<Expr> {
    ExprT::ArrayInit {
        elem_ty,
        elems,
        is_static,
    }
    .with_loc(loc)
}

fn mk_lvalue_var(loc: Rc<SourceInfo>, name: Rc<Ident>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Var(name))
}
fn mk_deref(loc: Rc<SourceInfo>, v: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Deref(v))
}
fn mk_lvalue_member(loc: Rc<SourceInfo>, v: Rc<Expr>, a: Rc<Ident>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Member(v, a))
}
fn mk_index(loc: Rc<SourceInfo>, base: Rc<Expr>, idx: Rc<Expr>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Index(base, idx))
}
fn mk_lvalue_err(loc: Rc<SourceInfo>, ty: Rc<Type>) -> Rc<Expr> {
    mk_ast(loc, ExprT::Error(ty))
}

fn mk_var_decl(loc: Rc<SourceInfo>, id: Rc<Ident>, ty: Rc<Type>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Decl(id, ty))
}
fn mk_let_stmt(loc: Rc<SourceInfo>, id: Rc<Ident>, ty: Rc<Type>, value: Rc<Expr>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Let(id, ty, value))
}
fn mk_decl_stack_array(
    loc: Rc<SourceInfo>,
    name: Rc<Ident>,
    elem_type: Rc<Type>,
    size: Rc<Expr>,
) -> Rc<Stmt> {
    mk_ast(
        loc,
        StmtT::DeclStackArray {
            name,
            elem_type,
            size,
        },
    )
}
fn mk_assign(loc: Rc<SourceInfo>, lhs: Rc<Expr>, rhs: Rc<Expr>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Assign(lhs, rhs))
}
fn mk_return(loc: Rc<SourceInfo>, v: Rc<Expr>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Return(Some(v)))
}
fn mk_return_void(loc: Rc<SourceInfo>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Return(None))
}
fn mk_call(loc: Rc<SourceInfo>, f: Rc<Expr>) -> Rc<Stmt> {
    StmtT::Call(f).with_loc(loc)
}
fn mk_if(loc: Rc<SourceInfo>, cond: Rc<Expr>, a: Stmts, b: Stmts, ensures: Exprs) -> Rc<Stmt> {
    StmtT::If {
        cond,
        then_branch: Rc::new(a),
        else_branch: Rc::new(b),
        ensures: Rc::new(ensures),
    }
    .with_loc(loc)
}
/// Whether `stmts` may leave by `return` or `goto`, as the emitter decides
/// it for the arms of an `if`.
fn stmts_may_exit(stmts: &Stmts) -> bool {
    crate::pass::emit_palow::may_exit(stmts)
}
fn mk_match_branch(patterns: Exprs, body: Stmts) -> Rc<MatchBranch> {
    Rc::new(MatchBranch {
        patterns: Rc::new(patterns),
        body: Rc::new(body),
    })
}
fn mk_match(
    loc: Rc<SourceInfo>,
    scrutinee: Rc<Expr>,
    branches: Vec<Rc<MatchBranch>>,
    default_branch: Stmts,
    ensures: Exprs,
) -> Rc<Stmt> {
    StmtT::Match {
        scrutinee,
        branches: Rc::new(branches),
        default_branch: Rc::new(default_branch),
        ensures: Rc::new(ensures),
    }
    .with_loc(loc)
}
fn mk_while(
    loc: Rc<SourceInfo>,
    cond: Rc<Expr>,
    invs: Exprs,
    requires: Exprs,
    ensures: Exprs,
    body: Stmts,
) -> Rc<Stmt> {
    StmtT::While {
        cond,
        inv: Rc::new(invs),
        requires: Rc::new(requires),
        ensures: Rc::new(ensures),
        body: Rc::new(body),
    }
    .with_loc(loc)
}
fn mk_break(loc: Rc<SourceInfo>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Break)
}
fn mk_continue(loc: Rc<SourceInfo>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Continue)
}
fn mk_stmt_err(loc: Rc<SourceInfo>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Error)
}
fn mk_assert(loc: Rc<SourceInfo>, v: Rc<Expr>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Assert(v))
}
fn mk_goto(loc: Rc<SourceInfo>, label: Rc<Ident>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::Goto(label))
}
fn mk_scope_end(loc: Rc<SourceInfo>, name: Rc<Ident>) -> Rc<Stmt> {
    mk_ast(loc, StmtT::ScopeEnd(name))
}
fn mk_label(loc: Rc<SourceInfo>, label: Rc<Ident>, ensures: Exprs) -> Rc<Stmt> {
    StmtT::Label {
        name: label,
        ensures: Rc::new(ensures),
    }
    .with_loc(loc)
}

pub fn parse_file(
    file_name: &str,
    include_paths: &[String],
    include_files: &[String],
    defines: &[String],
    compilation_database: Option<&str>,
    only_functions: &[String],
    identity: &crate::pass::linkage::UnitIdentity,
    vfs: &mut dyn VFS,
) -> (
    TranslationUnit,
    Diagnostics,
    crate::pass::linkage::UnitSymbols,
) {
    let mut ctx = Ctx::new(
        file_name.to_string(),
        include_paths.to_vec(),
        include_files.to_vec(),
        defines.to_vec(),
        compilation_database.unwrap_or_default().to_string(),
        only_functions.iter().cloned().collect(),
        vfs,
    );
    ctx.symbols.identity = identity.clone();
    generated::parse_file(&mut ctx);
    // An error clang reports inside a body that is not translated cannot make
    // the translation wrong, so it is reported as a warning. An error in the
    // function's signature still fails: the declaration is translated.
    for diag in &mut ctx.diagnostics.diags {
        if diag.level == DiagnosticLevel::Error
            && ctx.excluded_bodies.iter().any(|body| {
                body.file_name == diag.loc.file_name
                    && body.range.start <= diag.loc.range.start
                    && diag.loc.range.end <= body.range.end
            })
        {
            diag.level = DiagnosticLevel::Warning;
            diag.msg = format!("in a body --only-function excludes: {}", diag.msg);
        }
    }
    (ctx.translation_unit, ctx.diagnostics, ctx.symbols)
}
