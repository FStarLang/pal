#!/usr/bin/env python3
"""Verify linkage controls in both orders and relocated, byte-identical trees."""

import hashlib
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys

pal, fstar, original_out, cc = sys.argv[1:]
fixture = Path.cwd()
verify_make = Path(__file__).resolve().with_name("verify.mk")
work = fixture / "_cache/linkage-controls"
work.mkdir(parents=True, exist_ok=True)
source_files = sorted(fixture.glob("*.c"))
identical = len(source_files) == 2 and source_files[0].read_bytes() == source_files[1].read_bytes()
expected_file = fixture / "expected-verification-failures.txt"
expected = expected_file.read_text().split() if expected_file.exists() else []
error_text = fixture / "expected-verification-error.txt"
results = []


def run(command, directory, log_name, success=True):
    with (directory / log_name).open("w") as log:
        proc = subprocess.run(command, cwd=directory, stdout=log, stderr=subprocess.STDOUT)
    if success:
        assert proc.returncode == 0, (command, directory / log_name)
    else:
        assert proc.returncode != 0, command
    return proc.returncode


def manifest(out, renamed=None):
    """Hash the generated modules. `renamed` is a translated file's name and the
    one the reference has for it, which only the `// file.c:line` comments show."""
    def content(path):
        if renamed is None:
            return path.read_bytes()
        name, original = (re.escape(renamed[0]).encode(), renamed[1].encode())
        return re.sub(rb"(?m)^( *// )" + name + rb"(:\d+)$",
                      lambda m: m[1] + original + m[2], path.read_bytes())

    return {
        p.name: hashlib.sha256(content(p)).hexdigest()
        for pattern in ("*.fst", "*.fsti") for p in out.glob(pattern)
    }


reference = manifest(Path(original_out))


def check_proof_reuse(out):
    for filename, expected in (("expected-shared-proofs.txt", 1), ("expected-separate-proofs.txt", 0)):
        config = fixture / filename
        if not config.exists():
            continue
        for name in config.read_text().split():
            # A divergent function's body lives in `FuncImpl_f.fst`, behind
            # the `Func_f.fsti` signature.
            copies = sorted(out.glob(f"Func___pal_tu_*_{name}.fst")) or sorted(
                out.glob(f"FuncImpl___pal_tu_*_{name}.fst"))
            assert len(copies) == 2, (name, copies)

            def symbol(path):
                stem = path.stem.removeprefix("FuncImpl_").removeprefix("Func_")
                return f"Func_{stem}.func_{stem}"

            references = [
                (source, target)
                for source in copies for target in copies if source != target
                if symbol(target) in source.read_text()
            ]
            assert len(references) == expected, (name, references)


check_proof_reuse(Path(original_out))

# Selecting one body must not change its site identities. Each branch must
# refer to a different persistent object, including across header inclusions.
sites = fixture / "expected-static-sites.txt"
if sites.exists():
    for spec in sites.read_text().splitlines():
        name, count = spec.split()
        selected = work / ("selected-" + name)
        run([pal, "--only-function", name, "--outdir", str(selected), *map(str, source_files)],
            work, "selected.log")
        observed = set()
        for copy in Path(original_out).glob(f"Func___pal_tu_*_{name}.fst"):
            pattern = rf"\baddr_var_(__pal_tu_\w+___pal_block_\d+_{name})\b"
            body_sites = re.findall(pattern, copy.read_text().split("\n{")[-1])
            assert len(body_sites) == len(set(body_sites)) == int(count), copy
            assert not observed.intersection(body_sites), copy
            assert body_sites == re.findall(pattern, (selected / copy.name).read_text().split("\n{")[-1])
            assert all((selected / f"Global_{site}.fst").is_file() for site in body_sites)
            observed.update(body_sites)
        assert len(observed) == 2 * int(count)


def check_case(name, inputs, compare=True, native=False, two_private=False, renamed=None):
    case = work / name
    case.mkdir(parents=True, exist_ok=True)
    out = case / "out"
    run([pal, "--outdir", str(out), *map(str, inputs)], case, "translate.log")
    diagnostics = json.loads((out / "diagnostics.json").read_text())
    assert not any(d["severity"] == 1 for ds in diagnostics.values() for d in ds), diagnostics
    generated = manifest(out, renamed)
    if len(inputs) > 1:
        check_proof_reuse(out)
    if compare:
        assert generated == reference, {
            "case": name,
            "changed": sorted(k for k in generated if generated[k] != reference.get(k)),
            "missing": sorted(set(reference) - set(generated)),
        }
    expected_here = [n for n in expected if (out / (n + ".fst")).exists()]
    failures = case / "expected.txt"
    failures.write_text("\n".join(expected_here) + "\n")
    windows = sys.platform in ("win32", "cygwin", "msys")
    make_out = out.relative_to(case) if windows else out
    make_cache = "cache" if windows else case / "cache"
    run([
        "make", "-f", str(verify_make), "-j2", f"OUT_DIR={make_out}",
        f"CACHE_DIR={make_cache}", f"FSTAR_EXE={fstar}",
        f"EXPECTED_FAILURES_FILE={failures}", f"EXPECTED_FAILURE_TEXT_FILE={error_text}",
    ], case, "verify.log")
    for path in out.glob("Func_*.fst"):
        assert "admit" not in path.read_text(), path
        if path.stem not in expected_here:
            assert (case / "cache" / (path.name + ".checked")).exists(), path
    if two_private:
        assert len(list(out.glob("Func___pal_tu_*private_value.fst"))) == 2
        assert len(list(out.glob("Global___pal_tu_*private_number.fst"))) == 2
    if native:
        run([*shlex.split(cc), *map(str, inputs), "-o", str(case / "native")], case, "native-build.log")
        run([str(case / "native")], case, "native.log")
    results.append({"name": name, "manifest": generated, "expected_property_failures": expected_here})
    return generated


check_case("original-reverse", list(reversed(source_files)), native=(fixture / "native-check.c").exists(), two_private=identical)
for root_name in ("root-a", "different/depth/root-b"):
    tree = work / root_name / "source"
    tree.mkdir(parents=True, exist_ok=True)
    for pattern in ("*.c", "*.h"):
        for source in fixture.glob(pattern):
            shutil.copyfile(source, tree / source.name)
    inputs = [tree / p.name for p in source_files]
    for order, selected in (("forward", inputs), ("reverse", list(reversed(inputs)))):
        check_case(root_name + "/" + order, selected, native=(tree / "native-check.c").exists(), two_private=identical)
    alias = tree / "alias.c"
    if not alias.is_symlink():
        alias.symlink_to(inputs[0].name)
    check_case(root_name + "/alias", [alias, *inputs[1:]], two_private=identical,
               renamed=(alias.name, inputs[0].name))
    case = work / root_name / "duplicate-alias"
    case.mkdir(exist_ok=True)
    run([pal, "--outdir", str(case / "out"), str(inputs[0]), str(alias)], case, "reject.log", success=False)
    assert "duplicate selected translation unit" in (case / "reject.log").read_text()
    if identical:
        nested = []
        for side in ("left", "right"):
            directory = work / root_name / "same-basename" / side
            directory.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source_files[0], directory / "same.c")
            shutil.copyfile(fixture / "pal.h", directory / "pal.h")
            nested.append(directory / "same.c")
        current = check_case(root_name + "/same-basename-check", nested, compare=False, two_private=True)
        if root_name == "root-a":
            nested_reference = current
        else:
            assert current == nested_reference

if identical:
    single = check_case("single", source_files[:1], compare=False)
    assert "Func_private_value.fst" in single and "Global_private_number.fst" in single
    assert not any("__pal_tu_" in name for name in single)

if (fixture / "expected-shared-proofs.txt").exists():
    single = check_case("single", source_files[:1], compare=False)
    for name in (fixture / "expected-shared-proofs.txt").read_text().split():
        assert f"Func_{name}.fst" in single or f"FuncImpl_{name}.fst" in single, name
    assert not any("__pal_tu_" in name for name in single)

(work / "result.json").write_text(json.dumps(results, indent=2) + "\n")
print(f"{len(results)} linkage proof/order/relocation controls passed; two duplicate aliases rejected")
