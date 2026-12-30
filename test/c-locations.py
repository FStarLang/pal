#!/usr/bin/env python3
"""Add the C location to F*'s errors about generated code.

A generated `.fst` says where its code comes from in comments such as
`// swap.c:12`, and the nearest one at or above a line names the C line that
line comes from. After each `* Error N at <file>(line,col-...)` or
`* Warning N at ...` line of F*'s output whose file has such a comment, this
adds

      - C location: swap.c:12

Everything else passes through unchanged.

Usage: c-locations.py [--dir DIR]... [-- COMMAND...]

With a COMMAND, run it and annotate its output, and end as it does, by its
exit status or its signal; on POSIX, an interrupt, hangup or termination of
this is passed on to it. Output it sends to the same place on both streams
stays one stream, in its order, and what it writes at once, up to 64 KiB, is
written at once. If whatever reads the output goes away, the command is left
to find that out as it would without this. Without a COMMAND, annotate
standard input. An error that has a C location already, as under another
c-locations.py, gets no second one. F* names a file on its command line
without its directory, so such a name is looked for in each DIR.
"""

import io
import os
import re
import signal
import subprocess
import sys
import threading

HEADER = re.compile(rb"^\* (?:Error|Warning) \d+ at (.+)\((\d+),\d+-\d+,\d+\)")
COMMENT = re.compile(rb"^[ \t]*// (.+):(\d+)[ \t]*\r?$")
# A file name must not start a line of its own in the output.
UNPRINTABLE = re.compile("[\x00-\x1f\x7f-\x9f\u2028\u2029]")
LOCATED = b"  - C location: "


class Locator:
    def __init__(self, dirs):
        self.dirs = dirs
        self.files = {}

    def locations(self, path):
        """The C location in force at each line of `path`, or None."""
        if path not in self.files:
            try:
                with open(path, "rb") as f:
                    text = f.read()
            except OSError:
                self.files[path] = None
                return None
            at, where = None, []
            for line in text.split(b"\n"):
                m = COMMENT.match(line)
                if m:
                    name = m[1].decode("utf-8", "replace")
                    at = UNPRINTABLE.sub(lambda c: c[0].encode("unicode_escape").decode(), name)
                    at += ":" + m[2].decode()
                where.append(at)
            self.files[path] = where
        return self.files[path]

    def annotate(self, line):
        m = HEADER.match(line)
        if not m:
            return b""
        name = m[1].decode("utf-8", "surrogateescape").replace("\\", "/")
        directory, _, base = name.rpartition("/")
        for d in [directory] if directory else self.dirs or ["."]:
            where = self.locations(os.path.join(d, base))
            if where is not None:
                n = int(m[2])
                if not 0 < n <= len(where) or where[n - 1] is None:
                    return b""
                end = b"\r\n" if line.endswith(b"\r\n") else b"\n"
                return LOCATED + where[n - 1].encode() + end
        return b""

    def add(self, lines):
        """`lines`, with the C location after each error that has none yet."""
        return b"".join(line + (b"" if after.startswith(LOCATED) else self.annotate(line))
                        for line, after in zip(lines, lines[1:] + [b""]))


def pump(src, dst, locator):
    """Copy `src` to `dst`, annotated. Whether `dst` was closed."""
    held = b""
    try:
        # A read's whole lines in one write: what F* writes at once, an error
        # and its details, must not be split by the output of other runs. An
        # error that ends a read waits for the next line, its C location if it
        # has one.
        while data := src.read1(1 << 16):
            if not data.endswith(b"\n"):
                data += src.readline()
            lines = list(io.BytesIO(held + data))
            held = lines.pop() if HEADER.match(lines[-1]) else b""
            dst.write(locator.add(lines))
            dst.flush()
        dst.write(locator.add([held]))
        dst.flush()
        return False
    except BrokenPipeError:
        # Nothing reads what is left: stop reading, so that the command sees
        # the closed pipe, and keep the interpreter from writing to it again.
        os.dup2(os.open(os.devnull, os.O_WRONLY), dst.fileno())
        return True
    finally:
        src.close()


def same_file(a, b):
    try:
        x, y = os.fstat(a), os.fstat(b)
    except OSError:
        return False
    return (x.st_dev, x.st_ino) == (y.st_dev, y.st_ino) and x.st_ino != 0


def main(args):
    dirs = []
    while len(args) >= 2 and args[0] == "--dir":
        dirs.append(args[1])
        args = args[2:]
    if args[:1] == ["--"]:
        args = args[1:]
    locator = Locator(dirs)
    if not args:
        return -signal.SIGPIPE if pump(sys.stdin.buffer, sys.stdout.buffer, locator) else 0
    merged = same_file(1, 2)
    proc, pending = None, []

    def forward(signum, _):
        if proc is None:
            pending.append(signum)
        else:
            proc.send_signal(signum)

    # An interrupt, hangup or termination, such as make passes on, goes to the
    # command, also one that comes while it starts, and this then ends as it
    # does. One ignored here stays ignored, as for `nohup`. On Windows, Ctrl-C
    # reaches the command itself.
    if os.name == "posix":
        for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            if signal.getsignal(s) != signal.SIG_IGN:
                signal.signal(s, forward)
    else:
        signal.signal(signal.SIGINT, lambda *_: None)
    try:
        proc = subprocess.Popen(args, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT if merged else subprocess.PIPE)
    except OSError as e:
        print(f"{args[0]}: {e.strerror}", file=sys.stderr)
        return 127
    for s in pending:
        proc.send_signal(s)
    streams = [(proc.stdout, sys.stdout.buffer)]
    if not merged:
        streams.append((proc.stderr, sys.stderr.buffer))
    threads = [threading.Thread(target=pump, args=(src, dst, locator)) for src, dst in streams]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    return proc.wait()


if __name__ == "__main__":
    status = main(sys.argv[1:])
    if status < 0:
        if -status != signal.SIGKILL:
            signal.signal(-status, signal.SIG_DFL)
        os.kill(os.getpid(), -status)
        status = 128 - status
    sys.exit(status)
