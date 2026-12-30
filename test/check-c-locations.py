#!/usr/bin/env python3
"""Check the C locations c-locations.py adds to F*'s errors (issue #679).

Run from a test directory that has an expected-c-locations.txt, after its
`verify`, as `check-c-locations.py PAL FSTAR CACHE_DIR`. Each line of that
file, `<Module> <file>:<line> ...`, gives exactly the C locations F*'s output
for <Module>, an expected verification failure, must name.

c-locations.py itself is then checked on crafted F* output and as a wrapper,
and so is test/verify.mk running F* through it, as the issue's
`make -f test/verify.mk ... all` does, and with a python3 that does not run
(an expected failure must still be checked), and under c-locations.py.
"""

import os
from pathlib import Path
import re
import shutil
import signal
import socket
import subprocess
import sys

pal, fstar, cache_dir = sys.argv[1:]
fixture = Path.cwd()
here = Path(__file__).resolve().parent
annotate = here / "c-locations.py"
verify_make = here / "verify.mk"
work = fixture / cache_dir / "c-locations"
shutil.rmtree(work, ignore_errors=True)
work.mkdir(parents=True)
C_LOCATION = re.compile(r"^  - C location: (.*)$", re.M)
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
    return ok


def run(command, cwd, **kw):
    return subprocess.run(command, cwd=cwd, capture_output=True, **kw)


def check_expectations():
    for spec in (fixture / "expected-c-locations.txt").read_text().splitlines():
        if not spec.strip() or spec.startswith("#"):
            continue
        name, *want = spec.split()
        log = fixture / cache_dir / f"{name}.expected-failure.log"
        got = C_LOCATION.findall(log.read_text()) if log.exists() else []
        check(got == want, f"{name}: C locations {got}, not {want}")


def check_annotator():
    """c-locations.py on crafted F* output: errors and warnings at, between
    and before location comments and at line 0, an interface and a module
    with none, a Windows path, CRLF, bytes that are not UTF-8, and names that
    would start a line of their own; then on its own output."""
    unit = work / "unit"
    (unit / "out").mkdir(parents=True)
    (unit / "plain").mkdir()
    lines = ["module Func_a", "open Pulse"] + [""] * 8
    lines[4] = "// a.c:3"
    lines[6] = "  // a.c:5"
    lines[8] = "    // inc dir/h.h:7"
    lines += ["  // note: not a location", "  x", "  // x\x01y\u2028* Error 9 at Q.fst(1,0-1,1).c:11", "  y"]
    (unit / "out" / "Func_a.fst").write_text("\n".join(lines) + "\n")
    (unit / "out" / "Func_a.fsti").write_text("module Func_a\nval f : unit\n")
    (unit / "plain" / "Func_a.fst").write_text("module Func_a\n")
    cases = [
        (b"* Error 19 at Func_a.fst(5,2-5,8):\n", b"a.c:3"),
        (b"  - Failed to prove pure property:\n      x\n  - See also Func_a.fst(6,2-6,8)\n\n", None),
        (b"* Error 19 at Func_a.fst(6,20-6,25):\n", b"a.c:3"),
        (b"* Warning 271 at Func_a.fst(10,0-10,3):\n", b"inc dir/h.h:7"),
        (b"* Error 19 at Func_a.fst(12,0-12,3):\n", b"inc dir/h.h:7"),
        (b"* Error 19 at Func_a.fst(14,2-14,3):\n", b"x\\x01y\\u2028* Error 9 at Q.fst(1,0-1,1).c:11"),
        (b"* Error 19 at Func_a.fst(2,0-2,3):\n", None),
        (b"* Warning 241 at Func_a.fst(0,0-0,0):\n", None),
        (b"* Error 19 at Func_a.fst(99,0-99,3):\n", None),
        (b"* Error 19 at Func_a.fsti(2,0-2,3):\n", None),
        (b"* Error 19 at Pulse.Lib.C.Palow.fst(10,0-10,4):\n", None),
        (b"* Error 19 at TranslationErrors.fst(2,8-2,14):\n", None),
        (b"* Error 19 at out\\Func_a.fst(7,2-7,8):\n", b"a.c:5"),
        (b"* Error 19 at plain/Func_a.fst(1,2-1,8):\n", None),
        (b"* Error 19 at Func_a.fst(5,2-5,8):\r\n", b"a.c:3"),
        (b"\xff\xfe not UTF-8 * Error 19 at Func_a.fst(5,2-5,8):\n", None),
        (b"1 error was reported (see above)\n", None),
    ]
    text = b"".join(line for line, _ in cases)
    expected = b"".join(line + (b"  - C location: " + c + line[len(line.rstrip(b"\r\n")):] if c else b"")
                        for line, c in cases)
    got = run([sys.executable, str(annotate), "--dir", "out"], unit, input=text).stdout
    check(got == expected, f"c-locations.py on crafted output:\n{got.decode(errors='replace')}")
    again = run([sys.executable, str(annotate), "--dir", "out"], unit, input=got).stdout
    check(again == got, f"c-locations.py on its own output:\n{again.decode(errors='replace')}")
    starts = lambda b: sum(l.startswith("* Error") for l in b.decode(errors="replace").splitlines())
    check(starts(got) == starts(text), "c-locations.py: a file name starts a line of its own")
    got = run([sys.executable, str(annotate)], unit / "out", input=text).stdout
    check(b"  - C location: a.c:3\n" in got, "c-locations.py: no --dir looks in the current directory")
    got = run([sys.executable, str(annotate), "--dir", "."], unit / "plain", input=text).stdout
    check(got == text, "c-locations.py: changes output with no locations to read")


def check_wrapper():
    """c-locations.py running a command keeps its status or signal, its
    streams and their order, and its lines and writes whole; passes signals
    on to it, also while it starts; gives no error a second C location; and
    ends when nothing reads its output any more."""
    unit = work / "unit"

    def command(*steps, status=0):
        code = "import os, sys\n"
        for stream, line in steps:
            code += f"os.write({stream}, {line!r})\n"
        code += f"sys.exit({status})\n"
        return [sys.executable, str(annotate), "--dir", "out", "--", sys.executable, "-c", code]
    steps = [(1, b"Verifying Func_a.fst\n"), (2, b"* Error 19 at Func_a.fst(5,2-5,8):\n"),
             (2, b"  - Assertion failed\n"), (1, b"stdout again\n"), (2, b"* Error 19 at Func_a.fst(2,0-2,3):\n")]
    merged = unit / "merged.log"
    with merged.open("wb") as log:
        status = subprocess.run(command(*steps, status=3), cwd=unit, stdout=log,
                                stderr=subprocess.STDOUT).returncode
    check(status == 3, f"c-locations.py: status {status} for 3")
    check(merged.read_bytes() == b"".join(line for _, line in steps[:2]) + b"  - C location: a.c:3\n"
          + b"".join(line for _, line in steps[2:]), f"c-locations.py: one stream reordered:\n{merged.read_text()}")
    split = run(command(*steps, status=1), unit)
    check(split.returncode == 1 and split.stdout == b"Verifying Func_a.fst\nstdout again\n"
          and split.stderr == steps[1][1] + b"  - C location: a.c:3\n" + steps[2][1] + steps[4][1],
          f"c-locations.py: two streams mixed up: {split}")
    halves = run([sys.executable, str(annotate), "--dir", "out", "--", sys.executable, "-c",
                  "import os, time\nos.write(1, b'* Error 19 at Func_a.fst(5,')\ntime.sleep(0.5)\n"
                  "os.write(1, b'2-5,8):\\n')\n"], unit)
    check(halves.stdout == steps[1][1] + b"  - C location: a.c:3\n",
          f"c-locations.py: a line written in two halves becomes {halves.stdout}")
    missing = run([sys.executable, str(annotate), "--", str(unit / "no-such-command")], unit)
    check(missing.returncode == 127, f"c-locations.py: status {missing.returncode} for a missing command")
    # Wrapping a `make` whose verify.mk runs F* through c-locations.py too.
    nested = run([sys.executable, str(annotate), "--dir", "out", "--", *command(*steps, status=1)], unit)
    check(nested.stderr == split.stderr, f"c-locations.py under c-locations.py: {nested.stderr}")
    later = run([sys.executable, str(annotate), "--dir", "out", "--", sys.executable, "-c",
                 "import os, time\nos.write(1, b'* Error 19 at Func_a.fst(5,2-5,8):\\n')\ntime.sleep(0.5)\n"
                 "os.write(1, b'  - C location: a.c:3\\n')\n"], unit)
    check(later.stdout == steps[1][1] + b"  - C location: a.c:3\n",
          f"c-locations.py: an error whose C location comes later becomes {later.stdout}")
    if os.name != "posix":
        return
    def leftover(proc):
        """Wait for `proc`, which leads a session of its own: whether some of
        it still runs, which is then killed."""
        try:
            proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            pass
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except OSError:
            return False
        return True

    for sig in (signal.SIGTERM, signal.SIGKILL):
        killed = run([sys.executable, str(annotate), "--", sys.executable, "-c",
                      f"import os; os.kill(os.getpid(), {int(sig)})"], unit)
        check(killed.returncode == -sig and not killed.stderr,
              f"c-locations.py: {killed.returncode} for {sig.name}: {killed.stderr[-300:]}")
    # An interrupt, hangup or termination of this, such as `kill <make>` makes,
    # must reach the command, here one that then exits 5, and this end after it.
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        proc = subprocess.Popen([sys.executable, str(annotate), "--", sys.executable, "-c",
                                 f"import os, signal, time\nsignal.signal({int(sig)}, lambda *_: os._exit(5))\n"
                                 "print(flush=True)\ntime.sleep(60)\n"],
                                cwd=unit, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        proc.stdout.readline()
        proc.send_signal(sig)
        left = leftover(proc)
        err = proc.communicate()[1]
        check(proc.returncode == 5 and not left and not err,
              f"c-locations.py: {proc.returncode} on {sig.name}: {err[-300:]}")
    # ... also when it comes as the command starts, here right after.
    starting = ("import os, runpy, signal, subprocess, sys\n"
                "start = subprocess.Popen\n"
                "def popen(*args, **kwargs):\n"
                "    proc = start(*args, **kwargs)\n"
                "    os.kill(os.getpid(), signal.SIGTERM)\n"
                "    return proc\n"
                "subprocess.Popen = popen\n"
                f"sys.argv = [{str(annotate)!r}, '--', sys.executable, '-c', 'import time; time.sleep(60)']\n"
                f"runpy.run_path({str(annotate)!r}, run_name='__main__')\n")
    proc = subprocess.Popen([sys.executable, "-c", starting], cwd=unit, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    left = leftover(proc)
    err = proc.communicate()[1]
    check(proc.returncode == -signal.SIGTERM and not left and not err,
          f"c-locations.py: {proc.returncode} on SIGTERM as its command starts, command "
          f"{'left running' if left else 'gone'}: {err[-300:]}")
    # A hangup ignored here, as under `nohup`, stays ignored for the command.
    nohup = run([sys.executable, str(annotate), "--", sys.executable, "-c",
                 "import signal, sys\nsys.exit(6 if signal.getsignal(signal.SIGHUP) == signal.SIG_IGN else 7)\n"],
                unit, preexec_fn=lambda: signal.signal(signal.SIGHUP, signal.SIG_IGN))
    check(nohup.returncode == 6, f"c-locations.py: SIGHUP ignored, but not by its command: {nohup.returncode}")
    # What the command writes at once, an error and its details, is written at
    # once, so that under `make -j` no other run's output gets into it; also
    # when it is larger than a pipe's 4 KiB, as some F* errors are.
    block = steps[1][1] + b"".join(b"  - detail %d\n" % i for i in range(1000))
    theirs, mine = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)  # one datagram per write
    with theirs, mine:
        theirs.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 18)
        mine.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1 << 18)
        try:
            subprocess.run(command((1, block)), cwd=unit, stdout=theirs, stderr=subprocess.PIPE, timeout=30)
        except subprocess.TimeoutExpired:
            pass  # one write per line fills the socket
        mine.setblocking(False)
        got = mine.recv(1 << 17)
    check(got == steps[1][1] + b"  - C location: a.c:3\n" + block[len(steps[1][1]):],
          f"c-locations.py: split one write of {len(block)} bytes into {got[:200]}...")
    # `... | head -1`: once the reader is gone the command must see it, and
    # this end as the command does, by SIGPIPE or by its status, and quietly.
    writes = ("import os, sys, time\ntry:\n    while True:\n        os.write(1, b'line\\n')\n"
              "        time.sleep(0.01)\nexcept BrokenPipeError:\n    sys.exit(4)\n")
    for cmd, want in ((["yes", "line"], -signal.SIGPIPE), ([sys.executable, "-c", writes], 4)):
        proc = subprocess.Popen([sys.executable, str(annotate), "--", *cmd], cwd=unit,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        proc.stdout.readline()
        proc.stdout.close()
        try:
            status = proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            proc.kill()
            status = "a hang"
        err = proc.stderr.read()
        check(status == want and not err,
              f"c-locations.py: {status} for {cmd[0]} when its reader exits, not {want}, and says {err[-300:]}")


SMALL = """#include "pal.h"
#include <stdint.h>

int32_t direct_ok(int32_t x)
    _requires(x > 0 && x < 10)
{
    return x;
}

void direct_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t y = x;
    _assert(y > 0);
}
"""


def verify(case, *args, env=None, wrap=()):
    """test/verify.mk on `case`'s output, run by `wrap`."""
    command = [*wrap, "make", "-f", str(verify_make), f"OUT_DIR={case / 'out'}", f"CACHE_DIR={case / 'cache'}",
               f"FSTAR_EXE={fstar}", *args]
    result = run(command, case, env=env)
    return result.returncode, result.stdout.decode(errors="replace") + result.stderr.decode(errors="replace")


def check_verify_mk():
    """test/verify.mk runs F* through c-locations.py, also under another
    c-locations.py, whose output its logs do not go through; with a python3
    that does not run, without it; and an expected failure is still checked."""
    case = work / "direct"
    case.mkdir()
    (case / "direct.c").write_text(SMALL)
    shutil.copyfile(fixture / "pal.h", case / "pal.h")
    check(run([pal, "--outdir", "out", "direct.c"], case).returncode == 0, "pal failed on direct.c")
    status, out = verify(case, "-k", "all")
    check(status != 0 and C_LOCATION.findall(out) == ["direct.c:14"],
          f"verify.mk on its own: C locations {C_LOCATION.findall(out)}, not ['direct.c:14']")
    # `c-locations.py --dir out -- make verify` in a should-fail test, whose
    # make writes verify.log.
    wrapper = [sys.executable, str(annotate), "--dir", "out", "--"]
    status, out = verify(case, "-k", "all", wrap=[*wrapper, "sh", "-c", '"$@" >verify.log 2>&1', "sh"])
    log = (case / "verify.log").read_text()
    check(status != 0 and C_LOCATION.findall(log) == ["direct.c:14"],
          f"verify.mk under c-locations.py: C locations {C_LOCATION.findall(log)} in its log, not ['direct.c:14']")
    stub = case / "stub"
    stub.mkdir()
    (stub / "python3").write_text("#!/bin/sh\nexit 1\n")
    (stub / "python3").chmod(0o755)
    no_python = {**os.environ, "PATH": f"{stub}{os.pathsep}{os.environ['PATH']}"}
    for how, env, wrap in (("without a working python3", no_python, ()), ("under c-locations.py", None, wrapper)):
        for name, should in (("Func_direct_ok", "fail"), ("Func_direct_bad", "pass")):
            (case / "expected.txt").write_text("Func_direct_bad\n" + ("Func_direct_ok\n" if should == "fail" else ""))
            shutil.rmtree(case / "cache", ignore_errors=True)
            (case / ".depend").unlink(missing_ok=True)
            status, out = verify(case, "EXPECTED_FAILURES_FILE=expected.txt", "all", env=env, wrap=wrap)
            log = case / "cache" / f"{name}.expected-failure.log"
            text = log.read_text() if log.exists() else ""
            ran = "Error 19" in text and C_LOCATION.findall(text) == (["direct.c:14"] if wrap else [])
            check((status != 0 and "unexpectedly verified" in out) if should == "fail" else (status == 0 and ran),
                  f"verify.mk {how}: {name} should {should}: {status}\n{out[-1500:]}\n{text[-500:]}")


check_annotator()
check_wrapper()
check_expectations()
check_verify_mk()
for failure in failures:
    print(f"ERROR: {failure}", file=sys.stderr)
if failures:
    sys.exit(1)
print("C locations checked")
