#!/usr/bin/env python3
"""Check the struct layouts `pal --portable` states against clang.

Random structs and unions are translated with `--portable`, and the sizes,
alignments and offsets the generated modules state for `ptr_64 == false` and
for `ptr_64 == true` are compared, with `_Static_assert`, to the ones clang
computes for several 32-bit and 64-bit targets. No F* is run.

    test/layout-fuzz.py --pal target/release/pal --clang clang-22 -n 100000

Two kinds of translation unit are made, because one aggregate that is not laid
out again makes its whole unit keep the single-width layout: units of many
structs from the grammar that is meant to be laid out again ("plain"), and
units with one struct with something unusual in it ("odd"). Every unit has a
struct with a pointer and nothing else of note; the unit was laid out for both
widths if that one's size is stated for both.

The structs checked are those of such units with a pointer or a `size_t`
somewhere in them. A struct without any keeps the layout of the target clang
parsed for, with or without `--portable`, and is only counted.
"""

import argparse
import collections
import concurrent.futures
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile

TARGETS = {
    False: ["armv7-none-eabi", "riscv32-unknown-elf", "mipsel-linux-gnu", "i686-pc-windows-msvc"],
    True: ["x86_64-linux-gnu", "aarch64-linux-gnu", "arm64-apple-macos", "x86_64-pc-windows-msvc"],
}

PRELUDE = """#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
struct anchor { unsigned char c; void *p; };
"""

BUILTIN = [
    "_Bool", "char", "signed char", "unsigned char", "short", "unsigned short", "int", "unsigned",
    "long long", "unsigned long long", "float", "double",
]
EXACT = [f"{u}int{n}_t" for u in ("", "u") for n in (8, 16, 32, 64)]
POINTER = [
    "void *{}", "const char *{}", "size_t *{}", "int (*{})(int, void *)", "long **{}", "void *const {}",
    "void *restrict {}", "uint32_t *const restrict {}",
]

# Declarations of the member `{}` that are not meant to be laid out again, or
# that a target may lay out differently; with what they need declared first,
# where `@` is the struct's number.
ODD = [
    ("", "long {}"), ("", "unsigned long {}"), ("", "const long {}[2]"), ("", "long double {}"),
    ("", "ptrdiff_t {}"), ("", "intptr_t {}"), ("", "uintptr_t {}"), ("", "wchar_t {}"),
    ("", "int_fast16_t {}"), ("", "uint_fast32_t {}"), ("", "intmax_t {}"), ("", "int_least8_t {}"),
    ("", "const size_t {}"), ("", "volatile size_t {}"), ("", "const size_t {}[3]"),
    ("typedef const size_t t@;", "t@ {}"), ("typedef size_t t@;", "const t@ {}"),
    ("typedef long t@;", "t@ {}"), ("typedef long u@; typedef u@ t@[2];", "t@ {}"),
    ("typedef long long ptrdiff_t_@;", "ptrdiff_t_@ {}"),
    ("", "va_list {}"), ("", "__builtin_va_list {}"), ("typedef va_list t@;", "t@ {}"),
    ("typedef __builtin_va_list t@;", "t@ {}[2]"), ("struct i@ { va_list a; };", "struct i@ {}"),
    ("enum e@ { A@, B@ };", "enum e@ {}"), ("enum e@ { A@ = -1 };", "enum e@ {}"),
    ("enum e@ { A@ = 0x80000000u };", "enum e@ {}"), ("enum e@ { A@ = 0x7fffffff, B@ };", "enum e@ {}"),
    ("enum e@ { A@ = __SIZEOF_POINTER__ << 28 };", "enum e@ {}"), ("enum e@ { A@ = 4000000000 };", "enum e@ {}"),
    ("enum e@ { A@ = sizeof(long) << 28 };", "enum e@ {}"), ("typedef enum { A@, B@ } t@;", "t@ {}"), ("enum e@ { A@ = 1LL << 40 };", "enum e@ {}"),
    ("enum e@ : size_t { A@ };", "enum e@ {}"), ("enum e@ : long { A@ };", "enum e@ {}"),
    ("enum e@ : unsigned char { A@ };", "enum e@ {}"), ("enum e@ : uintptr_t { A@ };", "enum e@ {}"),
    ("typedef size_t t@; enum e@ : t@ { A@ };", "enum e@ {}"),
    ("enum __attribute__((packed)) e@ { A@ };", "enum e@ {}"),
    ("enum e@ { A@ = sizeof(void *) };", "char {}[A@]"), ("enum e@ { A@ = 3, B@ };", "char {}[B@]"),
    ("enum e@ { A@ = sizeof(long), B@ };", "char {}[B@]"), ("", "__typeof__(enum {{ X@ }}) {}"),
    ("", "unsigned char {}[sizeof(void *)]"), ("", "unsigned char {}[sizeof(long) + 1]"),
    ("", "unsigned char {}[_Alignof(size_t)]"), ("", "unsigned char {}[offsetof(struct anchor, p)]"),
    ("", "unsigned char {}[__SIZEOF_POINTER__]"), ("", "unsigned char {}[__SIZEOF_LONG__]"),
    ("", "unsigned char {}[(size_t)-1 > 0xffffffffu ? 8 : 4]"), ("", "unsigned char {}[SIZE_MAX >> 28 & 31]"),
    ("", "unsigned char {}[(~0ul >> 31) + 1]"), ("", "unsigned char {}['\\xff' < 0 ? 3 : 5]"),
    ("", "unsigned char {}[(-1L >> 1 & 1) + 2]"), ("", "unsigned char {}[4 * 2]"),
    ("", "unsigned char {}[2u * 0x80000001u]"), ("", "unsigned char {}[2 * __SIZEOF_POINTER__ + 1]"),
    ("", "unsigned char {}[(unsigned)sizeof(void *) + 1]"), ("", "unsigned char {}[4ul + 4]"),
    ("", "unsigned char {}[(unsigned)-1L % 7 + 1]"), ("", "unsigned char {}[0x100000001 * 0xffffffff >> 60]"),
    ("", "unsigned char {}[3 - 1]"), ("", "unsigned char {}[1 + (int)sizeof(long)]"),
    ("", "unsigned char {}[12ul]"), ("", "unsigned char {}[0]"),
    ("typedef unsigned char t@[sizeof(void *)];", "t@ {}"),
    ("typedef unsigned char t@[sizeof(void *)];", "t@ {}[2]"),
    ("struct i@ { unsigned char b[sizeof(void *)]; };", "struct i@ {}"),
    ("", "__typeof__(unsigned char[sizeof(void *)]) {}"), ("", "__typeof__(long) {}"),
    ("", "__typeof__(size_t) {}"), ("", "__typeof__(sizeof(int)) {}"), ("", "__typeof__((char *)0 - (char *)0) {}"),
    ("extern unsigned char g@[sizeof(void *)];", "__typeof__(g@) {}"), ("extern void *g@;", "__typeof__(g@) {}"),
    ("typedef __typeof__(unsigned char[sizeof(long)]) t@;", "t@ {}"), ("", "__typeof__(int) {}"),
    ("", "unsigned {} : 3"), ("", "uint64_t {} : 33"), ("", "size_t {} : 5"), ("", "_Bool {} : 1"),
    ("", "size_t : 0; char {}"), ("", "char {}; unsigned : 0"), ("", "long : 3; char {}"),
    ("struct i@ { unsigned char a; size_t : 0; unsigned char b; };", "struct i@ {}"),
    ("struct i@ { unsigned char a; unsigned : 4; unsigned char b; };", "struct i@ {}"),
    ("struct i@ { unsigned char a; long : 0; unsigned char b; };", "struct i@ {}[2]"),
    ("union i@ { unsigned char a; size_t : 9; };", "union i@ {}"),
    ("", "struct {{ unsigned char a; size_t : 0; unsigned char b; }} {}"),
    ("", "_Alignas(16) char {}"), ("", "_Alignas(void *) char {}"), ("", "int {} __attribute__((packed))"),
    ("", "void *{} __attribute__((aligned(16)))"), ("", "char {} __attribute__((aligned))"),
    ("typedef int t@ __attribute__((aligned(16)));", "t@ {}"),
    ("typedef uint64_t t@ __attribute__((aligned(4)));", "t@ {}"),
    ("typedef void *t@ __attribute__((aligned(2)));", "t@ {}[2]"),
    ("struct __attribute__((packed)) i@ { char a; void *b; };", "struct i@ {}"),
    ("struct __attribute__((aligned(16))) i@ { char a; };", "struct i@ {}"),
    ("#pragma pack(push, 2)\nstruct i@ { char a; void *b; };\n#pragma pack(pop)\n", "struct i@ {}"),
    ("#pragma pack(push, 1)\nstruct i@ { char a; int b; };\n#pragma pack(pop)\n", "struct i@ {}"),
    ("struct __attribute__((ms_struct)) i@ { char a; int b : 3; char c : 2; };", "struct i@ {}"),
    ("typedef struct i@ t@ __attribute__((aligned(16))); struct i@ { char a; };", "t@ {}"),
    ("typedef struct i@ t@; struct i@ { long a; };", "t@ {}"),
    ("typedef struct i@ t@; struct i@ { char a; t@ *b; enum { A@ = sizeof(long) } c; };", "t@ {}"),
    ("struct i@ { };", "struct i@ {}"), ("struct i@ { int n; char d[]; };", "struct i@ {}"),
    ("union i@ { };", "union i@ {}"), ("struct i@ { struct { } e; char c; };", "struct i@ {}"),
    ("", "_BitInt(7) {}"), ("", "unsigned _BitInt(37) {}"), ("", "_BitInt(128) {}"), ("", "__int128 {}"),
    ("typedef _BitInt(33) t@;", "t@ {}"), ("", "_Atomic int {}"), ("", "_Atomic(size_t) {}"),
    ("typedef int t@ __attribute__((vector_size(16)));", "t@ {}"), ("", "_Complex double {}"),
    ("typedef int t@ __attribute__((mode(pointer)));", "t@ {}"),
    ("typedef int t@ __attribute__((mode(word)));", "t@ {}"),
    ("", "int {} [[gnu::aligned(16)]]"), ("struct [[gnu::packed]] i@ { char a; int b; };", "struct i@ {}"),
    ("typedef char t@[]; struct i@ { int n; t@ d; };", "struct i@ {}"),
    ("", "void *_Nullable {}"), ("", "void __attribute__((address_space(1))) *{}"), ("", "max_align_t {}"),
    ("typedef unsigned long size_t_@;", "size_t_@ {}"), ("", "_Float16 {}"),
    ("", "unsigned char {} __attribute__((unused))"), ("", "union {{ long a; char b; }} {}"),
    ("", "union {{ const size_t a; void *b; }} {}"), ("", "struct {{ ptrdiff_t a; }} {}[2]"),
]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.known = []  # (type, depends on the width)
        self.defines = []  # the lines the struct being made needs before it

    def length(self):
        """An array length written in numbers, perhaps behind macros."""
        r = self.r
        n = r.choice(["%d", "%d", "%d", "(%d)", "2 * %d", "%dU + 1", "((2 * %d) + 1)"]) % r.randint(1, 9)
        for _ in range(r.choice([0, 0, 0, 1, 2])):
            self.n += 1
            self.defines.append(f"#define K{self.n} {r.choice(['%s', '(%s)', '(%s + 1U)']) % n}")
            n = f"K{self.n}"
        return f"[{n}]"

    def plain_member(self, name, depth):
        """A member from the grammar that is laid out again (unless what it
        is in gets too large for a 32-bit target)."""
        r = self.r
        k = r.random()
        if k < 0.22:
            base, dep = r.choice(POINTER), True
        elif k < 0.36:
            base, dep = "size_t {}", True
        elif k < 0.55:
            base, dep = r.choice(BUILTIN) + " {}", False
        elif k < 0.76:
            base, dep = r.choice(EXACT) + " {}", False
        elif k < 0.90 and self.known:
            t, dep = r.choice(self.known[-12:])
            base = t + " {}"
        elif k < 0.92:
            self.n += 1
            base = f"enum {{{{ E{self.n}, F{self.n} = {r.randint(1, 99)} }}}} " + "{}"
            dep = False
        elif depth < 3:
            kind = r.choice(["struct", "union"])
            body, dep = self.members(depth + 1, r.randint(1, 4))
            tag = ""
            if r.random() < 0.3:
                self.n += 1
                tag = f"n{self.n} "
            base = f"{kind} {tag}{{{{ {body.replace('{', '{{').replace('}', '}}')} }}}} " + "{}"
            if not tag and r.random() < 0.3:
                name = ""  # its members are the outer struct's
        else:
            base, dep = "uint16_t {}", False
        if name and r.random() < 0.25:
            name += "".join(self.length() for _ in range(r.choice([1, 1, 2])))
        if name and not base.startswith("size_t {") and r.random() < 0.12:
            base = r.choice(["const ", "volatile "]) + base
        return base.format(name) + ";", dep

    def members(self, depth, count):
        out, dep = [], False
        for _ in range(count):
            self.n += 1
            m, d = self.plain_member(f"m{self.n}", depth)
            out.append(m)
            dep |= d
        return " ".join(out), dep

    def plain(self, i):
        """A named struct or union, perhaps behind a typedef."""
        r = self.r
        kind = "union" if r.random() < 0.12 else "struct"
        self.defines = []
        body, dep = self.members(0, r.randint(1, 7))
        pre = "".join(d + "\n" for d in self.defines)
        if kind == "struct" and r.random() < 0.06:
            elem, d = r.choice([("uint8_t", False), ("uint64_t", False), ("void *", True), ("size_t", True)]
                               + [(t, d) for t, d in self.known if t.startswith(("struct ", "f"))][-4:])
            body += f" {elem} tail[];"
            src = f"{kind} s{i} {{ {body} }};"
            return pre + src, (kind, i, dep or d)
        src = f"{kind} s{i} {{ {body} }};"
        self.known.append((f"{kind} s{i}", dep))
        if r.random() < 0.2:  # a typedef made before what it names
            src = f"typedef {kind} s{i} f{i};\n{src}"
            self.known.append((f"f{i}", dep))
        if r.random() < 0.3:
            enum = f"enum {{ A{i}{r.choice(['', ' = 3'])}, B{i}, C{i} = {r.choice(['9', '0x7fffffff'])} }}"
            t = r.choice([f"{kind} s{i}", f"{kind} s{i}", r.choice(BUILTIN), r.choice(EXACT), "size_t", enum])
            length = r.choice(["", "", "[3]"])
            src += f"\ntypedef {t} t{i}{length};"
            self.known.append((f"t{i}", dep if t.endswith(f" s{i}") else t == "size_t"))
        return pre + src, (kind, i, dep)

    def odd(self, i):
        """A struct with a pointer and one or two unusual members."""
        r = self.r
        pre, parts = [], []
        for j in range(r.choice([1, 1, 1, 2])):
            d, m = r.choice(ODD)
            k = f"{i}_{j}"
            self.n += 1
            pre.append(d.replace("@", k))
            parts.append(m.replace("@", k).format(f"o{self.n}") + ";")
        self.defines = []
        for _ in range(r.randint(0, 2)):
            self.n += 1
            parts.append(self.plain_member(f"m{self.n}", 2)[0])
        self.n += 1
        parts.append(r.choice(["void *{};", "size_t {};"]).format(f"p{self.n}"))
        r.shuffle(parts)
        kind = "union" if r.random() < 0.05 else "struct"
        src = "\n".join(p for p in self.defines + pre if p) + f"\n{kind} s{i} {{ {' '.join(parts)} }};"
        return src, (kind, i, True)


NUM = r"(?:(\d+)sz|\(SizeT\.uint_to_t (\d+)\))"
CHOICE = re.compile(rf"\(if Pulse\.Lib\.C\.Palow\.Target\.ptr_64 then {NUM} else {NUM}\)")


def stated(path, stem):
    """What the module states: name -> (for 8-byte pointers, for 4-byte ones)."""
    out = {}
    with open(path) as f:
        text = f.read()
    for m in re.finditer(rf"^let {stem}_(sizeof|alignof|offsetof_\w+) : SizeT\.t = (.*)$", text, re.M):
        what, value = m[1], m[2].strip()
        if c := CHOICE.fullmatch(value):
            out[what] = (int(c[1] or c[2]), int(c[3] or c[4]))
        elif c := re.fullmatch(NUM, value):
            out[what] = (int(c[1] or c[2]),) * 2
        else:
            raise SystemExit(f"{path}: cannot read {value!r}")
    return out


def run(args, unit):
    """Translate one unit and check it. Returns counts and the mismatches."""
    number, kind, structs = unit
    count = collections.Counter()
    bad = []
    d = tempfile.mkdtemp(prefix=f"u{number}-", dir=args.work)
    try:
        src = os.path.join(d, "a.c")
        text = PRELUDE + "\n".join(s for s, _ in structs) + "\n"
        with open(src, "w") as f:
            f.write(text)
        count[kind] += len(structs)
        out = os.path.join(d, "out")
        p = subprocess.run([args.pal, "-q", "--portable", "-o", out, src], capture_output=True, text=True)
        anchor = os.path.join(out, "Struct_anchor.fst")
        if not os.path.exists(anchor):
            count[kind + ": not translated"] += len(structs)
            if kind == "plain":
                raise SystemExit(f"plain unit not translated: {p.stderr[-2000:]}\n{text}")
            return count, bad
        a = stated(anchor, "struct_anchor")
        if a["sizeof"] != (16, 8):
            count[kind + ": unit kept one width"] += len(structs)
            return count, bad
        checks = []
        for s, (k, i, dep) in structs:
            path = os.path.join(out, f"{k.capitalize()}_s{i}.fst")
            if not os.path.exists(path):
                count[kind + ": no module"] += 1
                continue
            if not dep:
                count[kind + ": no pointer or size_t"] += 1
                continue
            st = stated(path, f"{k}_s{i}")
            # A struct that could not be translated is an error, but its
            # module may still state offsets.
            if not st:
                count[kind + ": no layout stated"] += 1
                continue
            count[kind + (": checked" if "sizeof" in st else ": checked, offsets only")] += 1
            for what, value in st.items():
                if what.startswith("offsetof_"):
                    field = what[len("offsetof_"):]
                    if not re.fullmatch(r"[mop]\d+|tail", field):
                        continue  # the name given to an anonymous member
                    e = f"offsetof({k} s{i}, {field})"
                else:
                    e = f"{'sizeof' if what == 'sizeof' else '_Alignof'}({k} s{i})"
                checks.append((e, value, s))
        count["numerals"] += len(checks)
        for wide, targets in TARGETS.items():
            path = os.path.join(d, f"c{int(wide)}.c")
            with open(path, "w") as f:
                f.write(text)
                first = text.count("\n") + 1
                for e, value, _ in checks:
                    f.write(f'_Static_assert({e} == {value[0 if wide else 1]}, "");\n')
            for t in targets if checks else []:
                p = subprocess.run(
                    [args.clang, "-target", t, "-std=gnu23", "-ffreestanding", "-fsyntax-only", "-w",
                     "-ferror-limit=0", "-fno-caret-diagnostics", path],
                    capture_output=True, text=True)
                for m in re.finditer(r"^.*?:(\d+):\d+: (?:fatal )?error: (.*)$", p.stderr, re.M):
                    line = int(m[1]) - first
                    if line >= 0 and "static assertion failed" in m[2]:
                        e, value, s = checks[line]
                        bad.append((t, e, value[0 if wide else 1], s))
                    else:
                        bad.append((t, "clang: " + m[2], None, "\n".join(s for s, _ in structs)))
                if p.returncode and not re.search(r"error: ", p.stderr):
                    raise SystemExit(f"{t}: {p.stderr}")
        return count, bad
    finally:
        shutil.rmtree(d, ignore_errors=True)


def units(args):
    """The units, `--odd` of the structs in them being odd ones."""
    g = Gen(args.seed)
    i = number = 0
    odd = int(args.n * args.odd)
    while i < args.n - odd:
        g.known = []
        k = min(args.per_unit, args.n - odd - i)
        yield number, "plain", [g.plain(j) for j in range(i, i + k)]
        i += k
        number += 1
    # Every kind of odd member on its own, then mixtures.
    for d, m in ODD:
        for tail in ("void *p{0};", "size_t p{0};"):
            k = f"{i}_0"
            src = (d.replace("@", k) + f"\nstruct s{i} {{ " + m.replace("@", k).format("o0") + "; "
                   + tail.format(i) + " };")
            yield number, "odd", [(src, ("struct", i, True))]
            i += 1
            number += 1
    for _ in range(odd):
        g.known = []
        yield number, "odd", [g.odd(i)]
        i += 1
        number += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--pal", required=True)
    ap.add_argument("--clang", default="clang")
    ap.add_argument("-n", type=int, default=10000, help="structs")
    ap.add_argument("--odd", type=float, default=0.05, help="the share of odd ones")
    ap.add_argument("--per-unit", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--show", type=int, default=20, help="mismatching structs to print")
    args = ap.parse_args()
    total, wrong = collections.Counter(), {}
    with tempfile.TemporaryDirectory(prefix="pal-layout-fuzz-") as args.work, \
            concurrent.futures.ThreadPoolExecutor(args.j) as pool:
        for count, bad in pool.map(lambda u: run(args, u), units(args)):
            total += count
            for t, e, value, s in bad:
                wrong.setdefault(s, []).append((t, e, value))
    for k in sorted(total):
        print(f"{total[k]:9} {k}")
    for s, what in list(wrong.items())[:args.show]:
        print(f"\n{s.strip()}")
        for t, e, value in what[:4]:
            print(f"    {t}: {e}" + ("" if value is None else f" is not {value}"))
    print(f"{len(wrong)} structs with a wrong layout")
    if not total["plain: checked"]:
        print("no struct of the plain grammar was laid out for both widths")
        return 1
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
