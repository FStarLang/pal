use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Instant,
};

use crate::{
    diag::{Diagnostic, DiagnosticLevel, Diagnostics},
    ir::Location,
    vfs::{OverlayFS, RealFS, VFS},
};
use clap::Parser;

mod clang;
mod diag;
mod env;
mod hauntedc;
mod ir;
mod layout;
mod mayberc;
mod pass;
mod prims;
mod source_range_info;
mod vfs;

#[derive(Parser)]
#[command(about = "Translate C source files to verified Pulse/F* code")]
struct Cli {
    #[arg(long = "tmpdir", help = "Directory for intermediate temporary files")]
    tmpdir: Option<String>,

    #[arg(
        long = "outdir",
        short = 'o',
        help = "Output directory for generated .fst files"
    )]
    outdir: Option<String>,

    #[arg(
        long = "print-ir",
        help = "Print the intermediate representation and exit"
    )]
    print_ir: bool,

    #[arg(
        long = "time-passes",
        help = "Show timing information for each compiler pass"
    )]
    time_passes: bool,

    #[arg(
        long = "palow-permissive",
        help = "Report Palow's untranslated constructs as comments only, not as errors"
    )]
    palow_permissive: bool,

    #[arg(
        long = "portable",
        help = "Do not assume the byte order of the target clang parsed for; the proofs must then hold on every target"
    )]
    portable: bool,

    #[arg(
        long = "split-invariants",
        help = "Assert each conjunct of a loop invariant on its own before the invariant is re-established"
    )]
    split_invariants: bool,

    #[arg(long = "quiet", short = 'q', help = "Suppress diagnostic output")]
    quiet: bool,

    #[arg(
        long = "jobs",
        short = 'j',
        help = "Parse this many input files at once (default: the available parallelism)"
    )]
    jobs: Option<usize>,

    #[arg(
        short = 'p',
        long = "compile-commands",
        value_name = "PATH",
        help = "Compilation database to read: a build directory holding compile_commands.json or compile_flags.txt, or such a file itself. No database beside the source is then looked for"
    )]
    compilation_database: Option<String>,

    #[arg(short = 'I', help = "Additional include search paths")]
    include_paths: Vec<String>,

    #[arg(long = "include", help = "Header to include before each source file")]
    include_files: Vec<String>,

    #[arg(
        long = "only-function",
        help = "Translate only these named function bodies; other bodies become external declarations"
    )]
    only_functions: Vec<String>,

    #[arg(
        long = "only-function-in",
        value_name = "FILE",
        help = "Apply --only-function to this input file only; the other input files have every body translated"
    )]
    only_function_files: Vec<String>,

    #[arg(
        short = 'D',
        help = "Preprocessor definitions, e.g. -DFOO or -DFOO=bar"
    )]
    defines: Vec<String>,

    #[arg(help = "C source files to translate")]
    files: Vec<String>,
}

/// On macOS, system headers live in an SDK. Looking up the SDK path using
/// `xcrun` and setting SDKROOT.
#[cfg(target_os = "macos")]
fn set_default_sdkroot() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    if std::env::var_os("SDKROOT").is_some() {
        return;
    }
    let Ok(out) = std::process::Command::new("xcrun")
        .args(["--sdk", "macosx", "--show-sdk-path"])
        .output()
    else {
        return;
    };
    if !out.status.success() {
        return;
    }
    let path = OsStr::from_bytes(out.stdout.trim_ascii());
    if !path.is_empty() {
        // SAFETY: called at the top of main, before any threads exist.
        unsafe { std::env::set_var("SDKROOT", path) };
    }
}

/// Write `contents` to `path` only if the file doesn't already exist with
/// identical contents. This avoids bumping the timestamp and triggering
/// unnecessary F* reverification.
fn write_if_changed(path: &PathBuf, contents: &[u8]) {
    if let Ok(existing) = std::fs::read(path) {
        if existing == contents {
            return;
        }
    }
    std::fs::write(path, contents).unwrap();
}

/// Puts the source's names back into diagnostics about renamed locals.
fn restore_local_names(diags: &mut Diagnostics, local_names: &[ir::LocalName]) {
    for diag in &mut diags.diags {
        let names: HashMap<&str, &str> = local_names
            .iter()
            .filter(|l| {
                l.function.file_name == diag.loc.file_name
                    && l.function.range.start <= diag.loc.range.start
                    && diag.loc.range.start <= l.function.range.end
            })
            .map(|l| (&*l.name, &*l.source))
            .collect();
        if names.is_empty() {
            continue;
        }
        let is_ident = |c: char| c.is_alphanumeric() || c == '_';
        let mut msg = String::new();
        let mut rest = diag.msg.as_str();
        while let Some(c) = rest.chars().next() {
            let len = rest
                .find(|d| is_ident(d) != is_ident(c))
                .unwrap_or(rest.len());
            let (token, tail) = rest.split_at(len);
            msg.push_str(names.get(token).unwrap_or(&token));
            rest = tail;
        }
        diag.msg = msg;
    }
}

fn serialize_diags(diags: &Diagnostics) -> String {
    use std::collections::BTreeMap;

    // Group diagnostics by source file
    let mut by_file: HashMap<&str, Vec<lsp_types::Diagnostic>> = HashMap::new();
    for diag in &diags.diags {
        by_file
            .entry(&diag.loc.file_name)
            .or_default()
            .push(Diagnostic::to_lsp(diag));
    }

    // Serialize as { "file://...": [...], ... }
    let result: BTreeMap<String, Vec<lsp_types::Diagnostic>> = by_file
        .into_iter()
        .map(|(file, diags)| {
            let uri = if file.starts_with('/') {
                format!("file://{}", file)
            } else {
                format!("file:///{}", file)
            };
            (uri, diags)
        })
        .collect();

    serde_json::to_string_pretty(&result).unwrap()
}

fn make_vfs(cli: &Cli) -> Box<dyn VFS> {
    match &cli.tmpdir {
        Some(tmpdir) => {
            let mut overlayfs = OverlayFS::new(RealFS::new());
            let tmpdir = Path::new(tmpdir);
            for file in &cli.files {
                let file_name = vfs::absolute_file_name(file).unwrap();
                let contents = String::from_utf8(
                    std::fs::read(tmpdir.join(Path::new(&file_name).file_name().unwrap())).unwrap(),
                )
                .unwrap();
                overlayfs.add_overlay(file_name, contents);
            }
            Box::new(overlayfs)
        }
        None => Box::new(RealFS::new()),
    }
}

/// One input file, parsed on a worker thread.
///
/// The `Rc`s inside are created by that worker and are reachable from nothing
/// else: the worker's other values (the parse context, its cache of file
/// contents) are dropped by the worker itself, and the value is taken out only
/// after every worker has been joined. So no reference count is touched by two
/// threads at once.
struct ParsedUnit(ir::TranslationUnit, Diagnostics, pass::linkage::UnitSymbols);

// SAFETY: see `ParsedUnit`.
unsafe impl Send for ParsedUnit {}

/// Clang and the translation recurse on the nesting of the source; give a
/// worker as much stack as the main thread has.
const PARSE_STACK_SIZE: usize = 8 << 20;

fn main() {
    #[cfg(target_os = "macos")]
    set_default_sdkroot();

    let cli = Cli::parse();

    if cli.files.is_empty() {
        eprintln!("error: no input files");
        std::process::exit(1);
    }

    let mut vfs = make_vfs(&cli);

    // Parse all input files and combine into a single TranslationUnit
    let mut combined_tu = ir::TranslationUnit {
        main_file_names: Vec::new(),
        decls: Vec::new(),
        layouts: ir::LayoutTable::new(),
        pointer_size: 8,
        little_endian: true,
        max_align: 16,
        excluded_bodies: Default::default(),
        uses_address_spaces: false,
        local_names: Vec::new(),
    };
    let mut diags = Diagnostics::empty();
    let identities = pass::linkage::identities(&cli.files).unwrap_or_else(|message| {
        eprintln!("{message}");
        std::process::exit(1);
    });
    let mut units = Vec::new();

    // The source's own `-D` flags, plus `PALOW`. There used to be a second
    // memory model, and sources written for both still test `PALOW` to pick
    // the hand-written Pulse that belongs to this one.
    let mut defines: Vec<String> = cli.defines.clone();
    defines.push("PALOW".to_string());

    // `--only-function-in` scopes the selection to some of the input files.
    // Every body of the other files is translated, as without a selection.
    if !cli.only_function_files.is_empty() && cli.only_functions.is_empty() {
        eprintln!("error: --only-function-in needs at least one --only-function");
        std::process::exit(1);
    }
    let input_names: HashSet<String> = cli
        .files
        .iter()
        .map(|file| vfs::absolute_file_name(file).unwrap())
        .collect();
    let mut selected_files = HashSet::new();
    for file in &cli.only_function_files {
        let file_name = vfs::absolute_file_name(file).unwrap();
        if !input_names.contains(&file_name) {
            eprintln!("error: --only-function-in `{file}` is not an input file");
            std::process::exit(1);
        }
        selected_files.insert(file_name);
    }
    // The translation units the selection applies to, by the prefix of their
    // TU-local names. A selected static body is kept only in these; another
    // unit keeps its copy only if something there uses it, as without a
    // selection.
    let selected_units: Option<HashSet<String>> = (!selected_files.is_empty()).then(|| {
        cli.files
            .iter()
            .zip(&identities)
            .filter(|(file, _)| selected_files.contains(&vfs::absolute_file_name(file).unwrap()))
            .map(|(_, identity)| identity.prefix.clone())
            .collect()
    });

    let parse_start = Instant::now();
    let mut inputs: Vec<(String, &[String])> = Vec::new();
    for file in &cli.files {
        let file_name = vfs::absolute_file_name(file).unwrap();
        let only_functions: &[String] =
            if selected_files.is_empty() || selected_files.contains(&file_name) {
                &cli.only_functions
            } else {
                &[]
            };

        if let Err(error) = vfs.read_vfs_file(&file_name) {
            eprintln!("Cannot open {}: {}", file_name, error);
            std::process::exit(1);
        }
        inputs.push((file_name, only_functions));
    }

    // Each input file is parsed on its own, so the files are spread over
    // worker threads. The units are combined in input order afterwards, which
    // keeps the result and the diagnostics the same as a serial parse.
    let jobs = cli
        .jobs
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        .clamp(1, inputs.len());
    let next = AtomicUsize::new(0);
    let parsed: Vec<Mutex<Option<ParsedUnit>>> = inputs.iter().map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            std::thread::Builder::new()
                .stack_size(PARSE_STACK_SIZE)
                .spawn_scoped(scope, || {
                    // A worker's own cache of file contents: `Rc`s are not
                    // shared between threads.
                    let mut vfs = make_vfs(&cli);
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some((file_name, only_functions)) = inputs.get(i) else {
                            break;
                        };
                        let (tu, file_diags, symbols) = clang::parse_file(
                            file_name,
                            &cli.include_paths,
                            &cli.include_files,
                            &defines,
                            cli.compilation_database.as_deref(),
                            only_functions,
                            &identities[i],
                            &mut *vfs,
                        );
                        *parsed[i].lock().unwrap() = Some(ParsedUnit(tu, file_diags, symbols));
                    }
                })
                .unwrap();
        }
    });
    for unit in parsed {
        let ParsedUnit(tu, file_diags, symbols) = unit.into_inner().unwrap().unwrap();
        units.push((tu, symbols));
        diags.merge(file_diags);
    }
    pass::linkage::prepare(&mut units, &mut diags);
    let header_statics = pass::linkage::header_statics(&units);
    // A body one file's selection leaves out may be translated for another.
    let translated: HashSet<std::rc::Rc<str>> = units
        .iter()
        .flat_map(|(tu, _)| {
            tu.decls.iter().filter_map(|d| match &d.val {
                ir::DeclT::FnDefn(f) if !tu.excluded_bodies.contains_key(&f.decl.name.val) => {
                    Some(f.decl.name.val.clone())
                }
                _ => None,
            })
        })
        .collect();
    for (mut tu, _) in units {
        pass::exclude::forget_bodies(&mut tu, &translated);
        combined_tu
            .main_file_names
            .push(tu.main_file_names[0].clone());
        combined_tu.decls.extend(tu.decls);
        combined_tu.layouts.extend(tu.layouts);
        combined_tu.pointer_size = tu.pointer_size;
        combined_tu.little_endian = tu.little_endian;
        combined_tu.max_align = tu.max_align;
        combined_tu.excluded_bodies.extend(tu.excluded_bodies);
        combined_tu.uses_address_spaces |= tu.uses_address_spaces;
        combined_tu.local_names.extend(tu.local_names);
    }
    let defined: HashSet<&str> = combined_tu
        .decls
        .iter()
        .filter_map(|d| match &d.val {
            ir::DeclT::FnDefn(f) => Some(pass::linkage::source_name(&f.decl.name.val)),
            _ => None,
        })
        .collect();
    for name in &cli.only_functions {
        if !defined.contains(name.as_str()) {
            let pos = ir::Position {
                line: 1,
                character: 1,
            };
            diags.report(Diagnostic {
                loc: Location {
                    file_name: combined_tu.main_file_names[0].clone(),
                    range: ir::Range {
                        start: pos,
                        end: pos,
                    },
                },
                level: DiagnosticLevel::Error,
                msg: format!("--only-function `{name}` has no definition in the input files"),
            });
        }
    }
    if cli.time_passes {
        eprintln!(
            "  parse ({} files, {} decls): {:.3}s",
            cli.files.len(),
            combined_tu.decls.len(),
            parse_start.elapsed().as_secs_f64()
        );
    }

    // Run passes
    pass::builtins::builtins(&mut combined_tu);

    let t = Instant::now();
    pass::prune::prune(
        &mut combined_tu,
        &cli.only_functions,
        selected_units.as_ref(),
    );
    if cli.time_passes {
        eprintln!(
            "  prune ({} decls): {:.3}s",
            combined_tu.decls.len(),
            t.elapsed().as_secs_f64()
        );
    }

    let t = Instant::now();
    pass::merge::merge(&mut diags, &mut combined_tu);
    if cli.time_passes {
        eprintln!(
            "  merge ({} decls): {:.3}s",
            combined_tu.decls.len(),
            t.elapsed().as_secs_f64()
        );
    }

    // Scope checking waits until after `merge`, because a definition and its
    // declaration are separate declarations until then. C lets the two name
    // their parameters differently, and `_Use_decl_annotations_` gives the
    // definition the declaration's annotations, so between parsing and merging
    // a parameter refinement can legitimately mention a name the enclosing
    // declaration does not bind. `merge` is what reconciles the two.
    let t = Instant::now();
    pass::check::check(&mut diags, &mut combined_tu, "merge", false);
    if cli.time_passes {
        eprintln!("  check (post-merge): {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::scope_names::scope_names(&mut combined_tu);
    if cli.time_passes {
        eprintln!("  scope_names: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::restructure_goto::restructure_goto(&mut diags, &mut combined_tu);
    if cli.time_passes {
        eprintln!("  restructure_goto: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::decay::decay(&mut combined_tu);
    if cli.time_passes {
        eprintln!("  decay: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::elab::elab(&mut diags, &mut combined_tu);
    if cli.time_passes {
        eprintln!("  elab: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::collapse_unions::collapse_unions(&mut combined_tu);
    if cli.time_passes {
        eprintln!("  collapse_unions: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::normalize_casts::normalize_casts(&mut combined_tu);
    if cli.time_passes {
        eprintln!("  normalize_casts: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::check::check(&mut diags, &mut combined_tu, "normalize_casts", true);
    if cli.time_passes {
        eprintln!(
            "  check (post-normalize_casts): {:.3}s",
            t.elapsed().as_secs_f64()
        );
    }

    let t = Instant::now();
    pass::elim_cis::elim_simple_cis(&mut diags, &mut combined_tu);
    if cli.time_passes {
        eprintln!("  elim_cis: {:.3}s", t.elapsed().as_secs_f64());
    }

    let t = Instant::now();
    pass::check::check(&mut diags, &mut combined_tu, "elim_cis", true);
    if cli.time_passes {
        eprintln!("  check (post-elim_cis): {:.3}s", t.elapsed().as_secs_f64());
    }

    pass::exclude::excuse(&mut diags, &mut combined_tu);

    if cli.print_ir {
        println!("{}", combined_tu);
        return;
    }

    let t = Instant::now();
    let modules = pass::emit_palow::emit_palow(
        &combined_tu,
        &header_statics,
        diags.has_errors(),
        cli.portable,
        cli.split_invariants,
    );
    if cli.time_passes {
        eprintln!(
            "  emit ({} modules): {:.3}s",
            modules.len(),
            t.elapsed().as_secs_f64()
        );
    }
    // A gap the generated file owns up to is still a gap. While the
    // translation was being built, saying so in a comment was the point:
    // the comment is what made the coverage measurable, and turning a
    // missing feature into a hard failure would have stopped the whole
    // suite on the first one. There is nothing left to measure, so the
    // comment becomes an error -- a specification that is quietly weaker
    // than the one the user wrote is the failure mode this model exists to
    // rule out, and it should not be possible to get one by accident.
    // `--palow-permissive` is for a measurement run, which wants the
    // comments and the count back.
    if !cli.palow_permissive {
        for module in &modules {
            for (why, at) in pass::emit_palow::weakenings(module) {
                let loc = match &module.origin {
                    _ if let Some(at) = at => at,
                    Some(o) => Location {
                        file_name: o.file.clone(),
                        range: o.range,
                    },
                    None => {
                        let z = crate::ir::Position {
                            line: 1,
                            character: 1,
                        };
                        Location {
                            file_name: cli.files.first().cloned().unwrap_or_default().into(),
                            range: crate::ir::Range { start: z, end: z },
                        }
                    }
                };
                diags.report(Diagnostic {
                    loc,
                    level: DiagnosticLevel::Error,
                    msg: format!("`{}`: {}", module.module_name, why),
                });
            }
        }
    }
    // A `_pure` C function that is not an F* term is an ordinary `fn`, which
    // no specification can call: say so where it is.
    for module in modules
        .iter()
        .filter(|m| m.module_name.starts_with("Func_"))
    {
        let (Some(code), Some(o)) = (&module.code, &module.origin) else {
            continue;
        };
        for why in code.lines().filter_map(|l| l.strip_prefix("(* `")) {
            if why.contains("` is not an F* definition: ") {
                diags.report(Diagnostic {
                    loc: Location {
                        file_name: o.file.clone(),
                        range: o.range,
                    },
                    level: DiagnosticLevel::Warning,
                    msg: format!(
                        "`{}`: no specification can call it: `{}",
                        module.module_name,
                        why.split(" @at ").next().unwrap().trim_end_matches(" *)")
                    ),
                });
            }
        }
    }
    restore_local_names(&mut diags, &combined_tu.local_names);
    if let Some(outdir) = &cli.outdir {
        let outdir = Path::new(&outdir).to_path_buf();
        std::fs::create_dir_all(&outdir).unwrap();
        let mut generated_files: HashSet<PathBuf> = HashSet::new();
        for module in &modules {
            if let Some(code) = &module.code {
                let path = outdir.join(format!("{}.fst", module.module_name));
                write_if_changed(&path, code.as_bytes());
                generated_files.insert(path);
            }
            if let Some(iface) = &module.iface {
                let path = outdir.join(format!("{}.fsti", module.module_name));
                write_if_changed(&path, iface.as_bytes());
                generated_files.insert(path);
            }
        }
        // An IDE pointed at the output directory expects to find these
        // files, and `TranslationErrors` is what makes a translation
        // failure a *verification* failure rather than a silent gap.
        let errors_path = outdir.join("TranslationErrors.fst");
        write_if_changed(
            &errors_path,
            {
                let mut errors_code = "module TranslationErrors\n".to_string();
                if diags.has_errors() {
                    errors_code += "let _ = assert False\n";
                }
                errors_code
            }
            .as_bytes(),
        );
        generated_files.insert(errors_path);
        std::fs::write(
            outdir.join("source_range_info.json"),
            source_range_info::serialize(&modules),
        )
        .unwrap();
        std::fs::write(outdir.join("diagnostics.json"), &serialize_diags(&diags)).unwrap();
        // A module that is no longer generated has to go, or the next
        // verification run picks up a stale one and succeeds on code that
        // no longer exists.
        if let Ok(entries) = std::fs::read_dir(&outdir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if let Some(ext) = path.extension() {
                    if (ext == "fst" || ext == "fsti") && !generated_files.contains(&path) {
                        let _ = std::fs::remove_file(&path);
                    }
                }
            }
        }
    } else {
        for module in &modules {
            println!(
                "{}",
                module.code.as_ref().or(module.iface.as_ref()).unwrap()
            );
        }
    }
    if !cli.quiet {
        diags.print_to_stderr(&mut *vfs);
    }
}
