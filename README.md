<div align="center">



<img src="assets/pal-logo.png" alt="PAL" width="321"/>

# PAL


### Proof Annotation Language for C

[![CI](https://github.com/FStarLang/pal/actions/workflows/ci.yml/badge.svg)](https://github.com/FStarLang/pal/actions/workflows/ci.yml)
[![Rust 2024](https://img.shields.io/badge/Rust-2024_edition-DEA584.svg?logo=rust&logoColor=white)](https://www.rust-lang.org/)
[![Clang 20+](https://img.shields.io/badge/Clang-20%2B-262D3A.svg?logo=llvm&logoColor=white)](https://llvm.org/)
[![F\*/Pulse](https://img.shields.io/badge/F*%2FPulse-verified-5B2D8E.svg)](https://github.com/FStarLang/pulse)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

[Quick Start](#quick-start) · [Docs](#documentation)

</div>

---

PAL is a verification framework that lets you write C and prove it correct.
You annotate standard C code with contracts -- preconditions, postconditions,
loop invariants, ownership disciplines -- using macros from [`pal.h`](examples/pal.h), and PAL
handles the rest: it transpiles the annotated source into
[Pulse](https://github.com/FStarLang/FStar/tree/master/pulse) (a separation-logic-based
verification language built on [F\*](https://github.com/FStarLang/fstar)),
where the proofs are discharged automatically by the type checker.

The result is a single C codebase that both compiles with any standard C
compiler _and_ carries machine-checked correctness proofs. When `C2PULSE` is
not defined, all annotations vanish -- the code is plain C.

```c
#include "pal.h"

void swap(int *x, int *y)
    _ensures(*y == _old(*x) && *x == _old(*y))
{
    int tmp = *y;
    *y = *x;
    *x = tmp;
}
```

The `_ensures` annotation states the postcondition: after `swap` returns,
the values are exchanged. PAL translates this into a Pulse function whose
type encodes that contract. F\*/Pulse type-checks the generated code -- if
it passes, the implementation satisfies the spec. More availabe at [`examples/`](examples/).

---

## Quick Start

### Dependencies

| What | Version | Why |
|------|---------|-----|
| Clang / LLVM | 20+ (CI uses `llvm.sh 23`, currently 23.1.6) | libclang parses C |
| LLVM dev headers | same as Clang | `llvm-config`, `llvm-23-dev`, `libclang-cpp23-dev`, `libclang-23-dev` |
| g++ | recent | builds the C++ FFI ([`cpp/impl.cpp`](cpp/impl.cpp)) |
| Rust | 2024 edition | compiles the PAL binary |
| F\*/Pulse | nightly 2026-12-30 | verifies generated `.fst` output |

### Setup (Ubuntu / Debian)

These are the same steps CI runs
(see [`.github/workflows/ci.yml`](.github/workflows/ci.yml)):

```bash
# Clang 23 + LLVM dev packages
wget https://apt.llvm.org/llvm.sh
chmod +x llvm.sh
sudo ./llvm.sh 23
sudo apt update
sudo apt install -y clang-23 llvm-23-dev libclang-cpp23-dev g++ clang-tools-23 libclang-23-dev clang-format-23

# F*/Pulse nightly (pinned to the version CI uses)
./opt/install-fstar.sh --link-dir /usr/local/bin

# Rust (skip if already installed)
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

`llvm-config` (or `llvm-config-23`) must be on `PATH` -- the build script
calls it to find LLVM libraries.

### Setup (native Windows)

Use PowerShell 7 and MSYS2's **UCRT64** environment. PAL, Rust, Clang and
F* run as native Windows executables; WSL is not required. Enable Windows
Developer Mode (or clone from an elevated terminal) so Git can create the
test suite's symlinks.

Install these packages from an MSYS2 UCRT64 terminal:

```bash
pacman -Syu
pacman -S --needed make git python mingw-w64-ucrt-x86_64-rust \
  mingw-w64-ucrt-x86_64-clang mingw-w64-ucrt-x86_64-llvm \
  mingw-w64-ucrt-x86_64-clang-tools-extra
git -c core.symlinks=true -c core.autocrlf=false clone https://github.com/FStarLang/pal.git
```

Extract the `fstar-Windows_NT-x86_64.zip` asset from the F*/Pulse nightly
`2026-11-06`. Set the roots in PowerShell (the F* root must contain
`bin\fstar.exe`), then use the launcher:

```powershell
$env:PAL_MSYS_ROOT = 'D:\msys64'
$env:PAL_FSTAR_ROOT = 'C:\tools\fstar'
.\opt\windows.ps1 -Command @('make', 'test', '-j8')
.\opt\windows.ps1 -Command @('target/debug/pal.exe', '--print-ir', 'test/swap/swap.c')
.\opt\windows.ps1 # interactive UCRT64 shell in the checkout
```

The Windows build uses the selected C++ compiler's builtin-header directory.
Keep Clang and `llvm-config` on the same major version, and rebuild PAL after
moving or changing the toolchain. At run time, `pal.exe` prefers
`$PAL_CLANG_RESOURCE_DIR` if set, then `<dir of pal.exe>\..\lib\clang\<N>` if
it contains `include` (as in the binary package), then that build-time
directory. The MSYS2 packages must provide the shared
`clang-cpp` library; the versioned, static-only LLVM packages are not substitutes.
Linux continues to use its existing resource discovery and setup.

### Build & verify

```bash
make                    # Rust binary + Pulse support library
make test -j8           # translate every test case, verify with F*
cd test/swap && make                       # one test
cargo run -- --print-ir test/swap/swap.c   # just the IR
```

PAL emits code against the [Palow](palow.md) memory model.

82 test directories, each a C file that PAL translates and F\*/Pulse
verifies. Create a new one with `./test/new.sh my_test`.

### Binary packages

```bash
make package                              # dist/pal-<version>-<commit>-<os>-<arch>.tar.gz (.zip on Windows)
make package PACKAGE_OPTS="--fstar DIR"   # bundle F* and z3 from DIR (opt/install-fstar.sh --dest DIR)
make package PACKAGE_OPTS="--fstar-ref REF"  # bundle F* built from source at REF (Linux, macOS)
make package PACKAGE_OPTS="--fstar-src SRC"  # ... from an F* checkout or source package (Linux, macOS)
make package PACKAGE_OPTS=--check-pulse   # without --fstar: ship pulse/_cache, checked by fstar.exe
make package-test                         # unpack, translate and verify a few tests with the package
```

[`opt/package.sh`](opt/package.sh) builds a relocatable package on the
current platform, with `bin/pal`, the libclang-cpp and LLVM libraries it
loads (and their dependencies), and Clang's builtin headers in
`lib/clang/<N>/include`:

- **Linux**: needs `patchelf`. `bin/pal` loads its libraries from `lib/`; the
  package runs on any distribution with a glibc at least as recent as the
  build host's. `--llvm system` builds a small package that uses the
  system's libclang-cpp instead.
- **macOS**: build with Homebrew's `llvm`
  (`LLVM_CONFIG=$(brew --prefix llvm)/bin/llvm-config`). The dylibs in
  `lib/` are found via `@rpath` and ad-hoc signed. Packages are per
  architecture and need the macOS version of the build host or later, and
  the Xcode command line tools (PAL finds the SDK with `xcrun`).
- **Windows**: build from an MSYS2 UCRT64 shell (see above) with `zip`
  installed. The package is a zip with the DLLs next to `bin\pal.exe`; it
  needs no MSYS2 installation to run, but it does not include the C library
  headers (`stdlib.h`, `string.h`, ...). Clang finds them through a MinGW gcc
  on `PATH`; otherwise, point `pal.exe` to a MinGW-w64 sysroot that has them
  in `include/`, e.g. from MSYS2's `mingw-w64-ucrt-x86_64-headers`:
  `PAL_SYSROOT=C:/msys64/ucrt64`. (`PAL_SYSROOT`, passed to Clang as
  `--sysroot`, works on every platform.) To use the headers of MSVC and the
  Windows SDK instead, select the MSVC target with a `compile_flags.txt`
  next to the C sources containing `--target=x86_64-pc-windows-msvc`; Clang
  then finds the headers from `INCLUDE`, as set by a Visual Studio
  developer prompt (`vcvars64.bat`). `INCLUDE` is required: `pal.exe` is
  built with MinGW, and such builds of Clang cannot locate Visual Studio
  2017 or later by themselves. `opt/package-test.ps1` tests a
  package this way, with PowerShell only (no MSYS2).

On Linux and macOS, the C library headers come from the system as well
(`libc6-dev` or equivalent; the macOS SDK).

The package also contains `include/pal.h`, the Pulse support library in
`pulse/`, and `share/pal/run-fstar.sh` (and `run-fstar.cmd` on Windows),
which runs F\* with `pulse/` on the include path: `$PAL_FSTAR_EXE` if set,
else the bundled `fstar/bin/fstar.exe`, else `fstar.exe` on `PATH`. With
`--fstar DIR`, the package bundles in `fstar/` what verification needs from
that F\* binary distribution (`fstar.exe`, its checked standard and Pulse
libraries, and F\*'s default z3; `--fstar-z3 VER,...|all` for others), and
ships `pulse/_cache` checked by it. On macOS, the dylibs that `fstar.exe`
links (Homebrew's gmp and zstd) are copied next to it (`FSTAR_LIB_PATH`
tells `package.sh` where to find them if they are not where `fstar.exe`
expects them).

Instead of an F\* binary distribution, `--fstar-ref REF [--fstar-repo URL]`
bundles an F\* built from the sources at a branch, tag or full commit SHA
(default repository: `https://github.com/FStarLang/FStar.git`), on Linux and
macOS. [`opt/build-fstar.sh`](opt/build-fstar.sh) builds it the way F\*'s
nightlies are built (`make package ADMIT=1`; GNU make, `gmake` on macOS),
which needs OCaml (F\* uses 5.3.0) with F\*'s opam dependencies
(`build-fstar.sh --install-deps` installs them), gmp, and on macOS zstd
(`brew install opam make gmp zstd pkg-config`); it can also build into a
directory for `--fstar`:
`opt/build-fstar.sh --ref REF --dest DIR [--install-deps]`.
`--fstar-src SRC` builds F\* from a local F\* git checkout (in place;
uncommitted changes are recorded as `<commit>-dirty` with the sha256 of the
diff) or from an F\* source package, `fstar-src.tar.gz` or unpacked: the
OCaml sources of a bootstrapped F\*, made on Linux or macOS by F\*'s
`make package-src` or by `opt/build-fstar.sh --ref REF --make-src-package
OUTDIR`. On Windows, F\* builds from a source package only, in a Cygwin
shell with OCaml from opam (as F\*'s Windows builds do):
`opt/build-fstar.sh --src-package fstar-src.tar.gz --dest DIR`, then
`make package PACKAGE_OPTS="--fstar DIR"` from the MSYS2 shell.
`BUILDINFO` and `fstar/SOURCE` record the repository, ref, commit and kind
of sources. A shipped `pulse/_cache` is only usable
with the exact F\* that checked it (see `BUILDINFO`); otherwise re-check it
with `rm -rf pulse/_cache && make -C pulse FSTAR_EXE=fstar.exe`.
[`.github/workflows/package.yml`](.github/workflows/package.yml) builds the
packages, with F\* and z3, on Ubuntu 22.04, macOS 26 (arm64 and x86\_64) and
Windows, then translates and verifies tests with them on clean machines
without LLVM or F\* (on Windows, both with MSYS2's MinGW headers and with
MSVC's), and uploads them as workflow artifacts (run it manually
from the Actions tab). Its `fstar_ref` input (and `fstar_repo`) builds F\*
from source at that ref instead of using the pinned nightly: a Linux job
makes an F\* source package from it (or downloads the one at
`fstar_src_url`), from which each platform builds F\* (natively on arm64 and
x86\_64 macOS), Windows in a separate Cygwin job (all cached).

### Translate a file

```bash
cargo run -- -o out/ myfile.c            # emit .fst files
cargo run -- --print-ir myfile.c         # dump IR, no files written
cargo run -- --time-passes -o out/ myfile.c  # per-pass timing
```

F\* reports errors at lines of the generated `.fst`, whose `// myfile.c:12`
comments say which C line each part comes from. In a checkout,
`test/c-locations.py` adds that C location to F\*'s errors, as `make verify`
in a test directory does; `python3 test/c-locations.py --dir out/ < fstar.log`
does it for saved output, given the same `out/` that F\* checked to produce
the log. See [Internals](doc/internals.md#4-diagnostics).

### CLI

```
pal [OPTIONS] <FILES>...

  -o, --outdir <DIR>     where to write .fst output
  -p, --compile-commands <PATH>  compilation database to use (build dir or file)
  -I <PATH>              extra include search paths
      --include <FILE>   preinclude a header (repeatable, in order)
      --only-function <NAME>  select a function body (repeatable)
      --only-function-in <FILE>  apply the selection to this input file only (repeatable)
      --print-ir         print IR and exit
      --time-passes      show per-pass timing
  -q, --quiet            suppress diagnostics on stderr
      --tmpdir <DIR>     directory for intermediates
```

Without `--only-function`, all input function bodies are translated. With it,
every selected name must have a definition; excluded bodies are reported as
warnings and become external declarations, not verified implementations.
Selected bodies still undergo the normal strict translation checks. This lets
a verification build check an actual dependency implementation with an
annotation header supplied by `--include`, without copying its C body.
Preincluded headers follow any platform headers in the compilation database.
A selected definition in an included header remains a proof root even when
none of the input sources call it.

By default, PAL reads the nearest `compile_commands.json` or
`compile_flags.txt` in the source's directory or above it. `-p PATH` names the
database instead, as clang tooling does: a build directory containing either
file, or the file itself. PAL then reads only that database; one that cannot be
loaded is an error.

`--only-function-in` scopes the selection to some input files. In those files'
translation units only the named bodies are translated, as above; every body
of the other input files, and of the headers they include, is translated as
without `--only-function`. This lets one run check whole files together with a
few bodies selected from much larger files, which then share one translation of
every common declaration. The named file must be one of the inputs, and the
option needs at least one `--only-function`.

---

## Reviewing pull requests

Changes to the translator are easiest to judge by looking at the F\* code they
produce. Every pull request therefore gets an automatic comment showing a diff
of the output `pal` generates for the whole test suite, base versus head. The
full diff is also attached to the workflow run as the `pal-output-diff`
artifact.

Comment `!diff` on a pull request to regenerate the report on demand; the
"PR Output Diff" workflow can also be started manually from the Actions tab
for any pull request number. On-demand reports take a few minutes, since the
command waits for the run it started before posting.

The workflows live in [`.github/workflows/`](.github/workflows):
`pr-output-diff.yml` builds both revisions and computes the diff (via
[`.github/scripts/pal-snapshot.sh`](.github/scripts/pal-snapshot.sh)),
`pr-output-diff-comment.yml` posts it, and `pr-output-diff-command.yml`
handles the `!diff` command. Configure a `PAL_GIST_TOKEN` repository secret
(a token with the `gist` scope) to additionally publish each full diff as a
gist; without it the comment links to the artifact instead.

---

## Documentation

Detailed references live in [`doc/`](doc/):

| Document | Covers |
|----------|--------|
| [Surface syntax](doc/pal_surface_syntax.md) | Full annotation reference: contracts, ownership, refinements, ghost code, Pulse interop |
| [Palow](palow.md) | The memory model: design, how C data is represented, implementation log |
| [Internals](doc/internals.md) | Pipeline passes, IR design, Zngur FFI, diagnostics, output structure, Pulse support library |
| [doc/README.md](doc/README.md) | Documentation index: how to write specs, how C data is modeled in Pulse |

---

## License

[Apache 2.0](LICENSE)
