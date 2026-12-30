#!/usr/bin/env python3
"""Check the `// file.c:line` comments of the generated F*.

Run from a test directory that has an expected-location-comments.txt, after
its `verify`, as `check-location-comments.py PAL FSTAR OUT_DIR CACHE_DIR`.
Each line of that file is

    <Module> <file>:<line>...
        F* fails to verify <Module> (expected-verification-failures.txt): for
        each of its errors, in order, the comment nearest at or above the
        line F* reports it at;
    <Module> <file>:<line> at[#k] <text>
        the comment nearest at or above the (k-th) line of <Module> that is
        <text>, without its indentation.

Then sources made here check how comments name files: a header the same
however an include path spells it (relative, absolute, through `..`, from
another directory, in a moved tree), a link as written, and file names in
which F* would see a line break or code.
"""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

pal, fstar, out_dir, cache_dir = sys.argv[1:]
fixture = Path.cwd()
out = fixture / out_dir
verify_make = Path(__file__).resolve().with_name("verify.mk")
work = fixture / cache_dir / "location-comments"
shutil.rmtree(work, ignore_errors=True)
work.mkdir(parents=True)
COMMENT = re.compile(r"^ *// (.+:\d+)$")
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)


def location(lines, n):
    """The comment nearest at or above line `n` (1-based)."""
    for line in reversed(lines[:n]):
        m = COMMENT.match(line)
        if m:
            return m[1]
    return None


def check_expectations():
    for spec in (fixture / "expected-location-comments.txt").read_text().splitlines():
        if not spec.strip() or spec.startswith("#"):
            continue
        module, rest = spec.split(" ", 1)
        lines = (out / f"{module}.fst").read_text().split("\n")
        anchor = re.match(r"(\S+) at(?:#(\d+))? (.*)$", rest)
        if anchor:
            want, k, text = anchor[1], int(anchor[2] or 1), anchor[3]
            at = [i + 1 for i, line in enumerate(lines) if line.strip() == text]
            got = location(lines, at[k - 1]) if len(at) >= k else f"no line {text!r}"
            check(got == want, f"{module} at {text!r}: {got}, not {want}")
            continue
        want = rest.split()
        log = fixture / cache_dir / f"{module}.expected-failure.log"
        text = log.read_text(errors="replace") if log.exists() else ""
        # F* prefixes each message with `::error ...::(N) ` under GITHUB_ACTIONS.
        at = re.findall(rf"^(?:::error .*?::\(\d+\) )?\* Error \d+ at (?:.*[/\\])?{re.escape(module)}\.fst\((\d+),",
                        text, re.M)
        got = [location(lines, int(n)) for n in at]
        check(got == want, f"{module}: errors at {got}, not {want}")


def translate(case, cwd, *args):
    """pal on `args` from `cwd`: the generated modules, and the files their
    comments name."""
    result = work / case
    proc = subprocess.run([pal, "--outdir", str(result), *args], cwd=cwd, capture_output=True)
    check(proc.returncode == 0, f"{case}: pal failed: {proc.stderr.decode(errors='replace')[-500:]}")
    modules = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
               for pattern in ("*.fst", "*.fsti") for p in result.glob(pattern)}
    names = {m[1].rsplit(":", 1)[0] for p in result.glob("*.fst")
             for m in map(COMMENT.match, p.read_text().split("\n")) if m}
    return modules, names


HEADER = """#include <stdint.h>

static inline int32_t {0}(int32_t x)
    _requires(x > 0 && x < 100)
{{
    int32_t y = x;
    return y;
}}
"""


def check_include_paths():
    project = work / "tree" / "project"
    src = project / "src"
    (src / "include" / "sub").mkdir(parents=True)
    (src / "b").mkdir()
    (project / "x").mkdir()
    for d in (src, src / "b"):
        shutil.copyfile(fixture / "pal.h", d / "pal.h")
    (src / "include" / "util.h").write_text(HEADER.format("util_id"))
    (project / "x" / "ext.h").write_text(HEADER.format("ext_id"))
    (src / "a.c").write_text('#include "pal.h"\n#include "util.h"\n#include "ext.h"\n\n'
                             "int32_t a_use(int32_t x)\n    _requires(x > 0 && x < 10)\n"
                             "{\n    return ext_id(util_id(x));\n}\n")
    (src / "b" / "b.c").write_text('#include "pal.h"\n#include "sub/../util.h"\n\n'
                                   "int32_t b_use(int32_t x)\n    _requires(x > 0 && x < 10)\n"
                                   "{\n    return util_id(x);\n}\n")
    cases = [
        ("relative", src, "-I", "include", "-I", "../x", "a.c"),
        ("dot", src, "-I", "./include", "-I", "../x", "a.c"),
        ("absolute", src, "-I", str(src / "include"), "-I", str(project / "x"), "a.c"),
        ("absolute-input", src, "-I", "include", "-I", "../x", str(src / "a.c")),
        ("from-project", project, "-I", "src/include", "-I", "x", "src/a.c"),
        ("from-outside", project / "x", "-I", "../src/include", "-I", ".", "../src/a.c"),
        ("dotdot", src, "-I", "../src/include", "-I", "../src/../x", "a.c"),
    ]
    reference = None
    for case, cwd, *args in cases:
        modules, names = translate(case, cwd, *args)
        check(names == {"a.c", "include/util.h", "ext.h"}, f"{case}: comments name {sorted(names)}")
        reference = reference or modules
        check(modules == reference, f"{case}: the output differs from the first case's")
    moved = work / "moved" / "deeper" / "project"
    shutil.copytree(project, moved, symlinks=True)
    modules, _ = translate("moved", moved / "src", "-I", "include", "-I", "../x", "a.c")
    check(modules == reference, "a moved tree gives other output")
    _, names = translate("two-directories", src, "-I", "include", "-I", "../x", "a.c", "b/b.c")
    check(names == {"a.c", "b/b.c", "include/util.h", "ext.h"},
          f"two-directories: comments name {sorted(names)}")


def check_links():
    """A link is named as written: a linked directory that leads out of the
    inputs' directory, an input in one, and an input that is a link; and
    where the links lead does not show. A `..` after a link leads elsewhere
    than its spelling: the file goes by its base name, never by the name of
    the project's file at the spelling."""
    if os.name != "posix":
        return
    links = work / "links"
    src, outside = links / "project" / "src", links / "outside"
    vendor, shared = outside / "vendor", outside / "shared"
    for d in (src, vendor, shared, src / "common", src / "include", src / "deep" / "dir", outside / "common",
              outside / "include", outside / "x"):
        d.mkdir(parents=True, exist_ok=True)
    for d in (src, shared):
        shutil.copyfile(fixture / "pal.h", d / "pal.h")
    headers = {src / "util.h": "near_id", vendor / "util.h": "far_id", vendor / "far.h": "far_too_id",
               src / "common" / "c.h": "own_c", outside / "common" / "c.h": "far_c", src / "x.h": "top_x",
               src / "deep" / "x.h": "deep_x", src / "include" / "h.h": "own_h", outside / "include" / "h.h": "far_h"}
    for path, name in headers.items():
        path.write_text(HEADER.format(name))
    (vendor / "v.h").write_text('#include "../common/c.h"\n')
    (src / "deep" / "dir" / "v2.h").write_text('#include "../x.h"\n')
    (src / "vendor").symlink_to(vendor)
    (src / "vendor2").symlink_to(outside / "x")
    (src / "link").symlink_to("deep/dir")
    (src / "shared").symlink_to(shared)
    (src / "c.c").write_text('#include "pal.h"\n#include "util.h"\n#include "vendor/util.h"\n#include "far.h"\n'
                             '#include "common/c.h"\n#include "vendor/v.h"\n#include "x.h"\n#include "link/v2.h"\n'
                             '#include "h.h"\n\n'
                             "int32_t c_use(int32_t x)\n    _requires(x > 0 && x < 10)\n{\n"
                             "    return far_h(deep_x(top_x(far_c(own_c(far_too_id(far_id(near_id(x))))))));\n}\n")
    (shared / "d.c").write_text('#include "pal.h"\n#include <stdint.h>\n\n'
                                "int32_t d_id(int32_t x)\n{\n    int32_t y = x;\n    return y;\n}\n")
    (src / "alias.c").symlink_to("c.c")
    include = ["-I", "vendor", "-I", "vendor2/../include"]
    want = {"util.h", "vendor/util.h", "vendor/far.h", "common/c.h", "c.h", "x.h", "h.h"}
    reference, names = translate("links", src, *include, "c.c", "shared/d.c")
    check(names == want | {"c.c", "shared/d.c"}, f"links: comments name {sorted(names)}")
    for function, name in (("far_c", "c.h"), ("deep_x", "x.h"), ("far_h", "h.h")):
        got = {m[1].rsplit(":", 1)[0] for p in (work / "links").glob(f"Func*_{function}.fst")
               for m in map(COMMENT.match, p.read_text().split("\n")) if m}
        check(got == {name}, f"links: {function} is named {sorted(got)}, not {name!r}")
    modules, _ = translate("links-absolute", src, "-I", str(src / "vendor"), "-I", str(src / "vendor2/../include"),
                           "c.c", "shared/d.c")
    check(modules == reference, "links-absolute: the output differs from a relative `-I`'s")
    moved = links / "moved" / "deeper" / "project"
    shutil.copytree(links / "project", moved, symlinks=True)
    modules, _ = translate("links-moved", moved / "src", *include, "c.c", "shared/d.c")
    check(modules == reference, "links-moved: a moved tree gives other output")
    _, names = translate("alias", src, *include, "alias.c")
    check(names == want | {"alias.c"}, f"alias: comments name {sorted(names)}")


def check_line_breaks():
    """File names with what F* ends a `//` comment at, or reads code after."""
    if os.name != "posix":
        return
    case = work / "names"
    case.mkdir()
    shutil.copyfile(fixture / "pal.h", case / "pal.h")
    names = {"a\u2028b.c": "a?b.c", "a\u2029b.c": "a?b.c", "a\u0085b.c": "a?b.c", "a\x0bb.c": "a?b.c",
             "a\x0cb.c": "a?b.c", "a\rb.c": "a?b.c", "IN F*: x.c": "./IN F*: x.c",
             "IN F*:y.c": "./IN F*:y.c"}
    for i, name in enumerate(names):
        (case / name).write_text('#include "pal.h"\n#include <stdint.h>\n\n'
                                 f"int32_t f{i}(int32_t x)\n    _requires(x > 0 && x < 10)\n"
                                 "{\n    int32_t y = x;\n    return y;\n}\n")
    proc = subprocess.run([pal, "--outdir", "out", *names], cwd=case, capture_output=True)
    check(proc.returncode == 0, f"pal failed on the file names: {proc.stderr.decode(errors='replace')[-500:]}")
    for i, name in enumerate(names):
        lines = (case / "out" / f"Func_f{i}.fst").read_text().split("\n")
        got = {m[1].rsplit(":", 1)[0] for m in map(COMMENT.match, lines) if m}
        check(got == {names[name]}, f"{name!r} is named {sorted(got)}, not {names[name]!r}")
    proc = subprocess.run(["make", "-f", str(verify_make), "-j2", "OUT_DIR=out", "CACHE_DIR=cache",
                           f"FSTAR_EXE={fstar}", "all"], cwd=case, capture_output=True)
    log = (proc.stdout + proc.stderr).decode(errors="replace")
    checked = [i for i in range(len(names)) if (case / "cache" / f"Func_f{i}.fst.checked").exists()]
    check(proc.returncode == 0 and len(checked) == len(names),
          f"F* does not verify modules made from these file names:\n{log[-2000:]}")


check_expectations()
check_include_paths()
check_links()
check_line_breaks()
for failure in failures:
    print(f"ERROR: {failure}", file=sys.stderr)
if failures:
    sys.exit(1)
print("Location comments checked")
