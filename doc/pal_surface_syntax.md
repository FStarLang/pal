# PAL surface syntax

PAL programs are C files annotated with macros declared in `pal.h`. Under `-DC2PULSE` each macro expands to a Clang `__attribute__((annotate("pal-...")))`; without it the macros vanish and the file compiles as ordinary C.
These macros are used to give specifications to types and functions.
This document explains how to write these specifications using PAL; `palow.md` describes the memory model the generated Pulse is written in.

In the following, we differentiate between two kinds of annotations:
1. `_requires` / `_ensures` / `_invariant` / `_refine` are used to add specifications for functions and types as well as loop invariants.
2. When these annotations are not enough for specifying some function or for progressing the proof then PAL provides annotations such as `_ghost_arg`, `_ghost_stmt`, `_assert`, `_inline_pulse`, `_include_pulse` that reach the Pulse layer directly when the surface syntax isn't enough.

Ownership is generated: every pointer parameter's contract owns what it points at, every struct passed by value owns what its pointer fields reach, and every loop invariant carries the locals and pointees that are live across it. The annotations below change that default or add to it.

## Translation units and C linkage

In a multi-file invocation, private functions and file-scope objects are named
`__pal_tu_<hash>_<C name>` before dependency pruning, merging and emission.
The hash identifies the **owning input translation unit**, not the header
containing the declaration. Thus each inclusion of a shared header's statics
remains independent, even when the original definitions are byte-identical.
External names and single-file private names retain their existing spelling.

Identical header-local functions can share their body verification without
merging their TU-specific names. After elaboration, PAL compares the complete
function bodies, contracts and types, requiring the same header source range,
canonical C signature and compilation context. One deterministic representative
retains the original body; the other copies forward to it with their original
interfaces. Pure copies use a definition alias. The forwarding functions still
undergo interface/call checking, but do not repeat the original body proof.
Dependency names are not normalized: references to distinct TU-local objects or
helpers prevent reuse, as do macro-dependent differences in bodies or contracts.
Recursive and address-taken functions are conservatively excluded. Single-file
translation is unchanged.

PAL canonicalizes the selected input paths, finds their common parent ancestor,
and hashes each input's file name, or its normalized relative path if another
input has the same file name. Moving an unchanged selected
source tree to a different root, reversing the input order, or using a symlink
alias does not change those identities. Selecting one canonical file twice is
an error; hash collisions are checked explicitly. Changing the selected set or
its relative layout can change the identities of inputs that share a file name.
Multi-file inputs whose canonical
identity cannot be established are rejected rather than assigned guessed names.

Before name-based merging, PAL checks canonical C declarations, selected
compilation-command contexts, target/record layouts and translated type/object
representations. It rejects incompatible declarations and conflicting external
definitions instead of selecting a body by input order. Records translated
under a generated name (anonymous records such as `S_anon_range`, and
block-scope records such as `f__item`) are checked like tagged ones: a record
of another input with that name and a different layout or members, say a
`packed` `struct S_anon_range`, is rejected rather than merged. Equal inline definitions
from the same source range may merge. Compatible prototypes and existing global
`_pure`/`_opaque_to_smt` annotation merging remain supported. Shared external
objects select a compatible original declaration's representation deterministically,
preferring complete array extents and defining declarations, with logical TU paths
and type spelling as tie-breakers. This preserves typedef semantics while making
emitted type spelling independent of input order. Typedef expansion is used for
compatibility checking, not for erasing pointer-view definitions.

Compatibility checks are deliberately conservative: harmless command differences
or more complex compatible declarators may be rejected. Missing or ambiguous
compilation commands and failed Clang parses are explicit errors. Selected or
referenced linker aliases and block-scope static storage are unsupported, except
a function alias (see *Function aliases*).
Incompatible named type/Pulse representations are diagnosed, not silently merged.

C references are qualified while Clang still knows their bindings.
Specifications and C antiquotations track parameters, ghost bindings, locals and
quantifiers. Since the IR flattens bare C blocks, an antiquotation referring to
a private name after a same-named local declaration is conservatively rejected.
Raw unqualified `Func_`, `Funcptr_` and `Global_` references to private entities
are also rejected in multi-file mode; use supported C antiquotations instead.
The generated `__pal_tu_` namespace is reserved, including local and ghost binders.

The linkage tests verify genuine contracts and retained original bodies, reject
contradictory contracts for their actual value property, execute native 1/2 and
private-address controls, and compare every generated `.fst`/`.fsti` byte across
both input orders and two copied source roots. Absolute paths in diagnostic and
source-range JSON remain provenance, not portable module identity.

This does not add cross-translation-unit read-only analysis, expose later
definitions to eager argument classification, or extend expression lowering.

## Variadic calls with an ignored tail

PAL supports direct calls to variadic functions whose bodies do not access
the variadic arguments. The generated function and its calls contain only
the fixed parameters; extra arguments do not transfer ownership to the
callee.

For this initial support, ignored arguments must be literals (including
string literals), integer constant expressions, non-volatile/non-atomic scalar
or pointer local/parameter values, addresses of ordinary local variables or
parameters (including a local array, which decays to its address), or
computations over those that cannot be undefined: integer conversions, `~`,
`&`, `|`, `^`, unsigned `+`, `-` and `*`, and unsigned shifts by a constant
smaller than the width. Parentheses and implicit value conversions (including
default promotions) are allowed. Dereferences, member/subscript reads,
division, signed arithmetic, side effects, and other unsupported extra
expressions are rejected rather than silently skipping their evaluation.
An argument that is a pointer to non-`const` storage, or a struct holding one,
is an error unless something says the callee does not write through it
(`test/variadic_write`, `test/variadic_write_diag`): a `_requires` or
`_ensures` on the callee (`_ensures(true)` will do), a body that does not use
`va_start`, or a literal `printf` format without `%n`. Casting the argument to
a pointer to `const` also works.
Indirect variadic calls and variadic argument extraction are not supported.
A variadic function cannot be `_pure`, since its result could depend on the
arguments that are dropped, and a specification cannot pass variadic arguments
(`test/variadic_pure_diag`).

For example, `read_first(int *first, ...)` may return `*first`, and a caller
may use `read_first(&a, &b, &c)`. Only `&a` is passed in the generated Pulse
call. See `test/variadic_call/variadic_call.c`.

## Syntax for specifications

### Names in specifications

A specification names what C would name where it stands. In a function body, a struct or union tag, or a typedef, that a block declares hides a file-scope one from its declaration to the end of the block, in every annotation and in antiquotations; before the declaration, after the block, and in the function's own contract, the file-scope one is meant. Types a block declares can be named even if they hide nothing (`test/block_scope_spec_names`, `test/block_scope_spec_names_bad`). A block-scope variable, parameter or function hides a typedef too, so its name is then not a type. An enumerator declared in a function cannot be named in a specification; PAL reports it, so declare it at file scope (`test/block_scope_spec_names_diag`).

### Annotating function arguments
For every function, PAL by default adds pre and post conditions for every argument: the precondition requires ownership of what the argument points at, and the postcondition returns it (with an existentially quantified new value). The default fits most cases; the annotations below override it. Pointers are `ptr`, and ownership is stated with the predicate generated for the pointee's type (`int32_t_pts_to`, `struct_s_pts_to`, `array_pts_to`, ...). For `T *x` the default is

```
fn func_f (var_x: ptr) (#val_x: erased T)
  requires T_pts_to var_x 1.0R val_x
  ensures  exists* (val_x': T). T_pts_to var_x 1.0R val_x'
```

| C syntax                  | implicit resource in `requires` / `ensures` |
|---------------------------|---------------------------------------------|
| `T *x`                    | `T_pts_to var_x 1.0R val_x` at both ends (new value `val_x'` on the way out) |
| `const T *x`              | `preserves T_pts_to var_x perm_x val_x`: a fraction, and the value is unchanged |
| `const T _mutable *x`     | as `T *x`: the declaration opts out of the const reading, e.g. for a `_nullable` input that should be held at full permission |
| `_plain T *x`             | nothing: `x` is a bare address; the user supplies any ownership in `_requires` / `_ensures` |
| `_plain T x` (a value)    | nothing: for a struct, neither the `_own` of its pointer fields nor its type's or fields' `_refine`s; only refinements written on the parameter itself are stated |
| `_consumes T *x`          | `T_pts_to` in `requires` only — not returned |
| `_out T *x`               | `T_pts_to_uninit var_x` in `requires`, `T_pts_to` in `ensures` |
| `_nullable T *x`          | `unless_null var_x (T_pts_to var_x 1.0R val_x)` at both ends |
| `_allocated T *x`         | adds `freeable var_x <size>`: the block came from `malloc` and may be freed (usually with `_consumes`) |
| `_array T *x` / `T x[]`   | `array_pts_to T_repr <size> (SizeT.v T_alignof) var_x 1.0R val_x`, `val_x : Seq.seq T` |
| `_arrayptr T *x`          | nothing: a pointer into an array owned elsewhere (stated by hand, see `test/arrayptrs`) |
| `_cursor T **x`           | `ptr_pts_to var_x 1.0R var_x__arr` plus `unless_null var_x__arr (array_pts_to ... var_x__arr 1.0R val_x__arr)`: `*x` is null or points into an array the function owns for the call (see below) |
| `_cursor_from(s) T **x`   | as `_cursor`, but the slot is `null_or var_s (ptr_pts_to var_x 1.0R var_x__arr) (ptr_pts_to_uninit var_x)` on entry and the array starts at `s` when `s` is not null (see below) |
| `struct s x` (by value)   | `struct_s_own var_x 1.0R own_x` when `struct s` has owned pointer fields |
| `union u *x`             | also `union_u_own` (the live member's `_own`) when the contract reads through a pointer that member owns: `*x->a.p`, also under `_old` or `_live`; the body needs it to read through such a pointer or to lend the member whole. It is keyed on the union's whole value: a write to a field of the live member that the `_own` does not read (`x->a.n = 4`) carries it over, but a call that may write `*x` (non-`const`) must carry it in its own contract too, or the call is refused. A write to an owned pointer (`x->a.p = q`) or a switch of the live member leaves it keyed on the old value, so the function does not verify |
| `_core_ref T *f` (a field)| nothing: a non-owning back-pointer, left out of the struct's `_own` |
| `_owning _nullable T *f` (a field) | `unless_null x.fld_f (T_pts_to x.fld_f q s.own_f)` in the struct's `_own`: the one object `f` points at. `*s->f` needs a null test on `s->f`, and `_old(*s->f)` is refused; a store into `s->f` is not followed |

A function with no `_requires`/`_ensures` and no body PAL checks (only declared, or `_pal_admit`) keeps what it owns only as far as C's `const` does. For `const struct s *x` whose `struct_s_own` holds data reached through a pointer to non-`const`, `*x` is preserved but `struct_s_own` is required at `1.0R` and comes back at a new value, so a caller that only borrows `*x` cannot make the call; what `struct_s_own` reaches only through pointers to `const` (`const int *c`, `const int *const *cc`) and the lengths of its `_array` extents come back unchanged. A `const` on a pointer typedef (`const sp x`) is ignored. A body `--only-function` excludes is checked in a run of its own, so callers get the contract its declaration has there, as if the body were present.

Nothing about such a function says what else it writes, and C lets it write more than it owns. A function says something when it has a `_requires`, `_ensures` or `_pure`, or a `_refine` written on a parameter or its result. A function of the C standard library, and only of it, is specified by C (C11 7.1.4): one that C11 Annex B lists, that clang knows as the library's, with the library's type, in a hosted program, declared in a system header. Unless it is handed a function pointer, it writes no global and nothing its parameters reach beyond their pointees, so only the third rule below applies to it. A function of POSIX or another library is not the C library's (`strnlen`, `strdup`, `read`): it holds every global as any other does. Nor is a function of Annex B that clang does not know as a library function (among them `puts`, `putchar`, `fgets`, `atoi`, `rand` and `time`), so a claim about a global after `rand()` does not verify. A program that defines a C library function itself is not supported (C11 7.1.3p2): declared in a system header with the library's type, it is taken to be the library's. Nor is a function of the program's own, even in a header clang counts a system one (`-isystem`, `#pragma GCC system_header`; `test/extern_callee_system_diag`), under a library name with another type (`test/extern_callee_reach_diag`), or in a freestanding program (`-ffreestanding`, C11 4p6; `test/extern_callee_freestanding_diag`). Of any other:

- It may write any global, by name or through a function of this file it calls, by name or through an address it was handed, now or before. So it holds every global this file writes, as if its contract said `_live` of each, and gives each back at a value nothing is known of (`test/extern_callee_globals`). So does a body `--only-function` excludes that has no contract (`test/extern_callee_globals_selected`). Every function that calls one then holds every global too, so contracts grow with the number of globals times the number of functions.
- A call to it is an error when it may write memory its contract does not own: what a pointer to non-`const` that it reaches points at, where the contract does not follow that pointer. Through a parameter, that is `**pp` for `int **pp` or `int *const *pp`; `*p` for a `_core_ref`, `_plain` or `_arrayptr` parameter `p`, unless a refinement on it states that ownership; what a `_nullable`, `_core_ref`, self-referential, union member or array element pointer of a struct (a flexible array's too) points at, or a `_plain` one whose target no refinement of the struct or the field names; what the pointers of a struct reached through a pointer point at (`*o->s->p`); and for an `_out` parameter, what the pointers its target may already hold point at. Through a global, it is what a pointer to non-`const` stored in a global this file writes points at, whatever it points to (`*gp`, `*gs[i].p`, `*gv` for a `void *gv`; `test/extern_callee_global_diag`, `test/extern_callee_global_field_diag`, `test/extern_callee_global_void_diag`). Give the function a contract saying what it writes (`_ensures(true)` if nothing the caller can see), or make those pointers to `const` (`test/extern_callee_reach`, `test/extern_callee_reach_diag`). A `NULL` argument reaches nothing and is not refused. Its generated declaration requires such a parameter, but an `_out` one, to be `NULL` (`False` if it is not a pointer), so a call through a function pointer cannot pass anything else either. `_out` storage is checked at a call through a function pointer whose specification is such a function's as at a direct call.
- Passing it the address of an object inside a larger one is an error too, since C lets it reach the rest: an element of an array with others (also by decay, of a heap block, or past the start for an `_array` parameter), or the first member of a larger struct or union (C11 6.7.2.1p15), at any depth (`&o.in.a`, `&arr[0].a`, `&w.a[0]`), also through a local pointer, or through a function pointer whose specification is such a function's. This holds of a library function too (`strncpy(&buf[0], s, 2)`). A body is checked at its own calls as such a function is, at each pointer parameter it lets escape (`mid(&arr[0])` with `mid(int *q) { t(q); }`): one whose value, or one derived from it by a copy, an address, pointer arithmetic or a call, it stores anywhere (a local, a field, an element, through a pointer), passes to a call whose callee has no contract, does not take a pointer to `const` and is not a body that keeps it, or passes through a function pointer. Only reading through the parameter and comparing it keep it, so a body that copies it to a local first (`int *r = q;`) is refused this address even when it does no more.
- A call through a function pointer whose specification is that of a function holding globals is refused: the call does not pass them.
- Still assumed of such a call: that what a `void *` or a pointer to an incomplete type reaches through a parameter, other than a `void *` parameter itself, is unchanged; that a pointer it is given that this file does not derive from the address of a first member or an element of a larger object lets it reach nothing around its pointee: a member after the first (as `container_of` would), a pointer a call returned (`t(first(&s))`), one read back from memory where it was stored (`s.p = &arr[0]; t(s.p)`), and one handed on by a body `--only-function` leaves out that has a contract; that it keeps no address it is given past the call, where a later call to another such function could write through it; that what it owns comes back unfreed and not resized (e.g. by `realloc`); that it does not cast `const` away to write `*x` or what `_own` reaches through pointers to `const`, which C allows when the object was not *defined* `const` (C11 6.7.3p6); and of a C library function, that it writes no global and, through a pointer, only its pointee and what is around it.

A `void *` parameter of a function with no contract and no body PAL checks is not assumed to leave what it points at alone: no ownership can be stated of it, so a call that passes anything but `NULL` there is an error. Give the function a contract saying what it writes (`_ensures(true)` if nothing the caller can see), or declare the parameter `const void *` (`test/void_ptr_write_diag`). `memcpy`, `memmove`, `wmemcpy` and `wmemmove` without a contract are the exception, since C fixes their meaning. `memcpy(d, s, n)` and `memmove` of one whole object (`n` its size) is `*d = *s`. With `n` a constant or `k * sizeof(T)`, the first `k` elements of an array of `T` are copied from another array of `T`; `d` and `s` must be the start of the two arrays, and the arrays must not be in one object. Any other copy (between types, of part of an object, to or from the middle of an array) is an error (`test/memcpy_object`).

`free(p)` is translated only while `p` is known to hold the start of a block: one this body allocated, one a call returned as `_allocated`, or an `_allocated` parameter. `p` may be any local or struct field the block's address was copied to, so `c = b; b++; free(c);` verifies. After `p++`, `p -= n`, `p = NULL` or `p = q` (unless `q` holds a block), after a loop or an arm of an `if`, `switch`, `?:`, `&&` or `||` that may do one of these, and after a call that may change `p` through `&p` (unless it ensures `*x == _old(*x)` for that parameter `x`), it is refused as "a `free` of a pointer not known to hold the start of an allocated block" (`test/free_moved_block`, `test/free_moved_block_diag`).

`_nullable` and `_allocated` also apply to the return value: `_allocated _nullable T *f(...)` is the shape of an allocator.

`_allocated _nullable _array T *f(...)` returns a fresh heap array: under `return != 0` the `_ensures` can name its contents and length (`return[k]`, `return._length`), and every cell must have been written before it is returned. A `char`-sized `malloc(n)` (no `sizeof` factor) allocates an array of `n` elements, and `memcpy(d, s, n)` from a `T` array of the same byte-sized type fills the first `n` cells of such a fresh block; its value is `d`, so `return memcpy(d, s, n);` works (`test/alloc_array_return`). `wmemcpy(d, s, n)` likewise fills the first `n` cells of a fresh `malloc(m * sizeof(wchar_t))` block from a `wchar_t` array, as musl's `wcsdup` does (`test/alloc_wide_return`). A caller cannot yet take over such a returned array.

In the function that allocates it, an array from `calloc(n, sizeof(T))` can be accessed by element or by part of one (`p[i].f = v`, `p->f`, `(p + i)->f += v`, `p[i].a[j]`, `&p[i]` or `p + i` passed for a `T *`), and what is not written stays zero. This holds for a `T` made of integers, `_Bool`s, and arrays and structs of them. For any other `T` (one with a pointer field, say), and for `malloc`, an element holds no value at first: store it whole (`p[i] = (T){ ... };`) before accessing part of it, or PAL refuses the access. A loop that changes a `calloc`ed array forgets the values its `_invariant` does not state; there `p[j].f` can be named (`test/calloc_field_store`).

The body may dereference a `_nullable` parameter only where a null test on it has settled that it is not null: in the matching arm of `if (p)`, `if (p != NULL)` or `if (!p) return ...;`, of `p ? ... : ...`, of `if (p && ...)` / `if (p == NULL || ...)`, or on the right of `p && ...` / `p == NULL || ...`. The translation opens the guard there (`elim_unless_null`) and closes it again where the arm ends. A contract still cannot mention `*p` of a `_nullable T *p`, and a `_refine` behind the guard keeps the body from opening it. A `_nullable _array` parameter's contents and length (`a[k]`, `a._length`) can be named; each clause that does is read under `a != 0`.

`_cursor T **x` is an in/out position in a terminated array, as in `strsep(char **str, ...)`: `*x` is null or points at the start of an array the function owns for the call, and the function may store back a pointer into that array, or null. In the contract `*x` is the incoming pointer, `(*x)[k]` / `(*x)._length` the array's entry contents and length (in an `_ensures` written `_old((*x)[k])`), and `_old(*x)[k]` its contents at exit. In an `_ensures`, `*x` is the outgoing pointer: it can be compared with null and measured from the incoming one, `*x - _old(*x)`. `(*x)[k]` in an `_ensures` is rejected, since `*x` may have moved. The body reads `*x` into a local, tests it for null, and walks, reads and writes the array through it like an `_array` parameter (`test/cursor_strsep`). The parameter must be a plain `T **`, and callers of a function with a `_cursor` parameter are not supported yet.

`_cursor_from(s) T **x` is a `_cursor` that starts at the parameter `s` (a `_nullable _array T *s`) when `s` is not null, and at the incoming `*x` when it is, as in `strtok_r(char *s, const char *sep, char **p)`. With `s` not null `*x` need not be initialised on entry and is not read; the function stores the cursor there. In the contract `_old(*x)` (and `*x` in a `_requires`) is that starting point, `s` or the incoming `*x`, and the clauses are otherwise those of a `_cursor`: a `_requires` on `*x` (a terminator, a length bound) is about `s`'s array when `s` is not null. The body may test `s`, assign `s = *x`, and write `**x` and `*(*x)++ = 0` (`test/cursor_strtok`, `test/cursor_strtok_bad`). `return - _old(*x)` is the returned pointer's position in the cursor's array, so a contract can name where the token starts: `_exists(size_t l0 = return - _old(*x), ...)`.

Beyond ownership, the user typically also wants to constrain values. PAL provides the following annotations for adding extra contract clauses:

- `_requires(p)` / `_ensures(p)` — extra pre / post predicates on a function.
- `_preserves(p)` = `_requires(p) _ensures(p)`.
- `_preserves_value(x)` = `_ensures(x == _old(x))`.
- `_invariant(p)` / `_ensures(p)` on a loop — see below.
- `_decreases(p)` — termination measure on a `_rec` function (required there; not a loop annotation).
- `_assert(p)` — verification assertion inside a function body. It may quantify over array contents (`_exists(size_t m, m < c._length && c[m] == 0)`) and read through walked pointers (`*s`); those are read at their current values, as in an `_invariant` (`test/assert_quantified_array`). `_old(d[k])` there is the array's element on entry, as in an `_invariant`.

Inside any of these predicates the following spec-only constructs are available:

- `_old(x)` — value of `x` at function entry. In a body, `_old` of a local or a global is refused; a local index, as in `_old(p[i])`, is read at its current value. `_old` of a `_let`'s or a `_letimpure`'s own parameter is refused.
- `*p`, `p->f`, `a[i]` — the value behind a pointer, read off the contract's existential (`val_p`, `(val_p).fld_f`, `Seq.index val_a i`); no read is performed.
- `_exists(T i = w, p)` — an existential with a named witness: it means `_exists(T i, i == w && p)`, and is emitted as `p` with `i` bound to `w` (plus the range condition that makes `w` a `T`), so the solver need not find the instance itself. Any `_exists` whose body has a conjunct `i == w` (`w` not mentioning `i`) is emitted the same way; the two forms are the same proposition, so this changes no contract's meaning, only how easily it is proved. It is the way to discharge a callee's existential precondition whose witness the solver cannot guess: assert it, in the caller's terms, just before the call, quantifying over whatever the witness depends on (`_assert(_forall(size_t t, t < _old(h)._length && _old(h)[t] == 0 ==> _exists(size_t i = t - (h - _old(h)), ...)))`; `test/exists_witness`, `test/exists_witness_bad`). `_forall` takes no witness.
- `_forall(T i, _trigger(e1, ..., en), p)` / `_exists(T i, _trigger(...), p)` — a quantifier with an explicit SMT trigger (pattern). Without one the solver picks its own, typically `SizeT.v i`, which fires on every `size_t` in the context; under an invariant of the shape `_forall(size_t b, Q(b) ==> _exists(size_t j, R(j)))` every instance brings a fresh `j`, which instantiates every such quantifier again, and the solver loops. With `_trigger` the quantifier is instantiated only for the terms the trigger names: `_forall(size_t b, _trigger(_BIT(b)), b < 256 && _BIT(b) ==> ...)` only on the `_BIT(...)` reads the context actually has. A `_trigger` takes one or more terms, which form a multi-pattern (the instance needs all of them); several `_trigger(...)` groups, all before the body, are alternatives (any one suffices). It is emitted as `forall (var_i: SizeT.t). {:pattern (t1); (t2) \/ (t3)} ...`, where each `tk` is the term's translation exactly as the body's translation reads it (`seen[b]` is `Seq.index val_seen (SizeT.v var_b)`, and a `_let` call is the `_let`'s application), so that the pattern matches the body's own terms; what the term needs to be defined (the index bound) is the body's, not the pattern's. A trigger is a term, not a proposition: comparisons, connectives, `!`, conditionals, quantifiers and constants are rejected, as are a trigger group that does not mention the bound variable and a trigger that is just the variable itself; in an `_assert` a trigger may not read memory the body does not. A trigger may contain arithmetic (`b / 64`), but since the solver matches modulo equalities rather than arithmetic, it fires only on terms that contain the same arithmetic. An `_exists` that is emitted with its witness (see below) has no quantifier left, and its triggers are dropped (`test/quantifier_trigger`, `test/quantifier_trigger_bad`).
- `x._length` — length of an `_array`'s sequence (`Seq.length val_x`). It is a `_specint`, so arithmetic on it is mathematical: `j < s._length - m` states `m + j < s._length` without `size_t` wraparound (`test/spec_length_sub`).
- `_live(x)` — the storage of `x` exists. For a local in a loop invariant, or a parameter, the generated frame already says so, and `_live` translates to `True`; for a mutable global it is the global's points-to (see below).
- `_specint` — arbitrary-precision integer (ghost arithmetic); `(_specint) e` turns a machine integer into a mathematical one, so overflow bounds can be stated.
- A cast to a C integer type in a contract is C's conversion: `(size_t)-1` is `SIZE_MAX`, `(size_t)n` of an `ssize_t` is `n` reduced modulo `2^64` and `(uint8_t)(x + 1)` is reduced modulo 256 (`spec_to_unsigned`/`spec_to_signed` in `Pulse.Lib.C.Palow.Scalar`); a value already in range is unchanged. A subscript `a[k]` with a `_specint` `k` is the position `k` itself, which must be within the array (`test/spec_cast_wrap`).
- Contract arithmetic applies C's integer promotions and usual arithmetic conversions: with `unsigned char a, b`, `a - b` is the `int` difference (possibly negative), not a byte subtraction modulo 256, and `-a` is the negated `int` (`test/spec_int_promotion`).
- Unsigned arithmetic in a contract (`m + k` on `size_t`) is the mathematical result reduced modulo the type's range, written over the operands' numbers (`spec_to_unsigned`), not a new machine integer; where the operator is partial (a checked `size_t` `+`), its definedness condition joins the clause's guards and the sum is the plain number: `d[m + k]` under `_forall(size_t k, ...)` gives the solver no `size_t` term built from `k` to instantiate the quantifier on again (`test/spec_unsigned_index`).
- Bitwise operators `&`, `|`, `^`, `~`, `<<` and `>>` on unsigned operands in a contract are `FStar.UInt.logand`/`logor`/`logxor`/`shift_left`/`shift_right` at the operand's width (64 for `size_t`), and `~x` is `2^w - 1 - x`, all over the operands' numbers: `((set[b / 64] >> (b % 64)) & 1) != 0` reads a bit of a word. A shift amount must be below the width, which joins the clause's guards like an array index; a `_specint` on the left of a shift is rejected (`test/spec_bitwise`).
- `_slprop` — type cast that declares a separation-logic predicate (in `_refine`, or on an `_inline_pulse` clause).
- `$(...)` — antiquotation: splice a C-level entity into an `_inline_pulse` body (see the Antiquotation section under Pulse interop).

Pure builtins with a Pulse model may be used in specifications too, e.g. `__builtin_bswap64(x)` is `Pulse.Lib.C.UInt64.bswap64 x`.

In function bodies, an integer constant expression built from literals and operators (`(size_t)-1/UCHAR_MAX`, `ONES * (UCHAR_MAX/2+1)`) is emitted as a single literal of its type, so it carries no overflow or division obligations. Expressions mentioning `sizeof`/`_Alignof`, enumerators, or whose evaluation is undefined (`INT_MAX + 1`) are translated operator by operator as before (`test/int_const_fold`).

In function bodies, `__builtin_mul_overflow(a, b, result)` supports unsigned
operands of at most 64 bits and a nonvolatile unsigned 32-bit destination.
The definition-backed `Pulse.Lib.C.Palow.Checked` operation always writes the
low 32 bits of the mathematical product and returns true exactly when that
product does not fit in 32 bits. It requires exclusive destination storage,
including for a discarded return value; initialized cells and writable field
loans are supported. Signed operands, wider inputs, other destination widths,
and volatile destinations are rejected. This stateful builtin cannot appear
in a specification.

### Loop invariants

Loops (`while` / `for` / `do-while`) carry their own contracts via `_invariant` and `_ensures`. PAL generates the ownership part of the invariant — one existential per live local and pointee — and adds every `_invariant(p)` clause, reading each C name as the existential's value. So an invariant usually states only the facts:

```c
uint32_t acc = 0;
for (uint32_t ctr = 0; ctr < x; ctr = ctr + 1)
  _invariant(ctr <= x && acc == ctr * y)
{
  acc = acc + y;
}
```

lowers to:

```
while (((uint32_t_read loc_ctr) `UInt32.lt` var_x))
  invariant exists* (inv_acc: UInt32.t) (inv_ctr: UInt32.t).
    uint32_t_pts_to loc_acc 1.0R inv_acc **
    uint32_t_pts_to loc_ctr 1.0R inv_ctr **
    pure ((UInt32.v inv_ctr <= UInt32.v var_x) /\ (UInt32.v inv_acc == spec_to_unsigned 4294967296 (UInt32.v inv_ctr * UInt32.v var_y)))
{ ... }
```

With `--split-invariants`, where an iteration reaches the closing brace, the body first asserts each conjunct of the invariant on its own (every `_invariant` clause, split at top-level `&&`, in order): `assert (pure (UInt32.v (uint32_t_read loc_ctr) <= UInt32.v var_x)); assert (pure (...acc...))`. Each is then its own SMT query with the conjuncts before it in hand, so a long invariant does not become one large query and a failure names the conjunct that is not preserved (`test/invariant_clauses`, `test/invariant_clauses_bad`). Clauses are read at the loop head's scope; ownership clauses (`_live`) are skipped, and a conjunct that cannot be written as an `_assert` stops the list there. The invariant is still checked whole afterwards, as it is on a `continue` and in a loop with `_requires`/`_ensures`. The flag is off by default: an extra query is not always cheaper than Pulse's own check of the whole invariant (a quantified clause can time out on its own where the whole check passes), so it is a tool for localising a failure and for invariants too large for one query.

Inside `_invariant`:

- Parameters and locals are in scope by name; there is no `this`. `_old(x)` is the value at function entry.
- `_live(x)` is accepted but unnecessary (the frame is generated).
- A local array (`size_t bs[4] = { 0 };`, or one cleared by `memset(bs, 0, sizeof bs)`) is named by its current contents, as an `_array` parameter is: `bs[i]` reads element `i`, with `i < 4` a well-formedness guard. The same holds in an `_assert`, an `if`'s `_ensures` and a label's `_ensures`. For an array declared without an initializer, reading `bs[i]` also claims that element has been written (`test/local_array_spec`, `test/local_array_spec_bad`).
- A local holding a checked `malloc`/`calloc` block is named the same way: `b[i]` for an array of them, with `b._length` its length, and `*b` for a single initialized object. The invariant keeps the length, and the contents only of a block the loop does not change; what a loop's stores leave in the cells is for a clause to say. Freeing the block needs nothing. Passing it to an `_array` parameter, or returning it, needs every cell written, so after a loop that fills a `malloc`ed block the clause is needed: `_invariant(_forall(size_t j, j < k ==> b[j] == 0))` also claims the cells below `k` are written (`test/heap_loop_fill`, `test/heap_loop_fill_bad`). Without it F* rejects the call, at `array_somes`.
- Ownership PAL does not generate — a helper predicate, part of an array named through an `_arrayptr` — goes in an slprop clause: `_invariant(_inline_pulse(Helpers.claim $(lo) $`arr))`. `` $`name `` there is quantified by the invariant (see `test/arrayptrs`).

#### Pointers walked through an array

A loop may move a pointer through an `_array` parameter instead of indexing it, as musl's string functions do:

```c
size_t wcslen(_array const wchar_t *s)
  _requires(_exists(size_t i, i < s._length && s[i] == 0))
  _requires(s._length <= 1000000)            // `s - a` must fit in ptrdiff_t
  _ensures(return < s._length && s[return] == 0)
  _ensures(_forall(size_t k, k < return ==> s[k] != 0))
{
  const wchar_t *a;
  for (a=s; *s; s++)
    _invariant(s - a < _old(s)._length)
    _invariant(_forall(_specint k, 0 <= k && k < s - a ==> a[k] != 0));
  return s-a;
}
```

A reassigned array parameter, or a local pointer, is *walked* when every value it is given comes from one `_array` parameter: a copy of it or of another walked pointer, `p ± n`, `p++`/`p--`/`++p`/`--p`, `p += n`, `c ? p : q`. `*p`, `p[i]`, `*p++` and `*(p + i)` on it read and write the owning array at wherever `p` points now. PAL adds to every loop invariant that each walked pointer is inside that array's allocation at an element boundary (`walk_ok`); that it is *in bounds* is for the `_invariant` to say. A pointer given values from two arrays, or from an array and anything else, is refused at the access. Stepping a walked pointer forward (`p++`, `p += n`, `p + n`) needs only that the new position is at most the array's length; PAL proves it stays a `walk_ok` pointer one step further from the array's ownership (`array_walk_next`), without nonlinear arithmetic.

In a loop `_invariant` or an `_assert` -- not a function's `_requires`/`_ensures`, where there are no walked pointers and `p - q` is refused -- for pointers walked through the same array:

- `p - q` is the number of elements between them, a mathematical integer; `p < q` and `p <= q` compare positions. Either may be the array parameter itself (`p - s`, `s <= p`). `_old(s)` is the parameter's entry value, the array's base. The same holds in `_assert`. A pointer of another element type walked over the array (`word *wd = (void *)d;` over bytes) steps by its own type -- `wd + 1` is 8 bytes on -- but `wd - w0` is refused, since its position counts the array's elements: write `(unsigned char *)wd - d` (`test/ptr_word_step`, `test/ptr_word_diff_diag`).
- Anything combined with a position is mathematical too: `(l - _old(l)) + n == _old(n)`, `l - _old(l) == _old(n) - n` and `_forall(size_t k, k < s - a ==> ...)` compare numbers, not `ptrdiff_t` values, and a `_exists(size_t i, ...)` whose witness is where a pointer stopped needs no hint. A conversion that keeps every distance (to `ptrdiff_t`, `int64_t` or `_specint`) is read through; one that can change it is the converted value, as in C: `(uint8_t)(p - a)` is the count modulo 256, not the count. The `size_t` arithmetic itself still wraps: `_old(n) - n` is the wrapped difference, so an invariant using it also states `n <= _old(n)`.
- A `_specint` subscript need not be bounded below by a literal `0`: `_forall(_specint k, d - a <= k && k < a._length ==> a[k] == _old(d[k]))` reads `a[k]` only where `0 <= k` too, as PAL makes the subscript's well-formedness (`0 <= k`, `k < length`) part of the read.
- `p[k]`, `*p` and `p._length` are relative to where `p` points: `p._length` is the number of elements left. `_old(p)[k]` is the array at entry. A `_specint` subscript may reach behind `p`, so a walked parameter with no local keeping its base names the array's *current* element `k` counted from the entry position as `d[k - (d - _old(d))]` (musl's `__stpcpy`, `test/array_walk_relative`). `_base(d)[k]` is sugar for it, `d[(_specint)k - (d - _old(d))]`: the current element `k` counted from where `d` started (`test/array_walk_base_sugar`). Both are emitted as the array's element `k`, the same term as a base local's `a[k]`.
- A walked pointer the loop does not move (`a` above) keeps its value; a `const` array's contents are its entry contents.
- A local that copies an array parameter before the parameter moves and is never reassigned (`wchar_t *a = d;`) is the array's base for the whole body, and `a[k]` is the same term as the contract's `d[k]`: a quantified `_assert` or `_invariant` through `a` matches an `_ensures` that says it about `d` (`test/array_walk_base`).

`*(unsigned char *)p` on an array of `char` is the element converted to `unsigned char`, and so is `*l` where `const unsigned char *l = (void *)_l` walks a `char` array (musl's `strncmp`); a write through such a pointer stores the byte with the written value's representation. In a contract `l - _l` between the two signednesses is a position difference too. A subscript is a `size_t`, so read behind a walked pointer with `*(p - 1)`, not `p[-1]`. `test/array_pointer_walk` has `wcslen`, `strcmp`, `memchr`, `memcpy` and a backward walk.

In an `_invariant`, `_old(d._length)` and `_old(d)._length` are the length on entry. An array a loop writes keeps its length (a write replaces an element), and PAL says so in the invariant unless the loop calls a function, whose contract would have to.

A function can return a pointer into an array it is passed: `_ensures(return == s + i)` (or `(wchar_t *)(s + i)`) with a `size_t i` is `elem_ptr esize s i`, the pointer `i` elements past `s`. A caller then treats the result as a pointer walked through the array it lent: when exactly one pointer parameter appears as `return == p` or `return == p + e` in the callee's `_ensures`, `z = f(s, ...)` makes `z` a walked pointer of `s`, so `z - s` is a position and `*z` reads `s` there (behind an `if (z)` when the result may be null). `test/array_walk_followups` has musl's `wmemchr`, `wcsnlen`, `wcschr`-like `s + wcslen(s)`, `wmemset`, `wmemcpy` and `strncmp`.

A `void *` parameter declared `_array` (or `_arrayptr`) is an array of `unsigned char`, the type through which C lets any object be read and written: musl's `void *memset(_array void *dest, int c, size_t n)` walks it through `unsigned char *s = dest;`. A contract reads it as `((unsigned char *)dest)[k]` (C does not subscript a `void *`), and `return == dest` compares the `void *` result with it. A caller passes an `_array` of `unsigned char` (`test/array_void_bytes`), or of `char`/`signed char`, which the callee sees as its bytes: the callee's `((unsigned char *)p)[k]` is the caller's `(unsigned char)s[k]`, a byte the callee writes is the `char` with that representation, and a pointer it returns into the array (`return == (void *)((unsigned char *)p + i)`) is a walked pointer of the caller's `char` array (musl's `strrchr` calling `__memrchr`, `strnlen` calling `memchr`; `test/array_char_as_bytes`). Arrays of wider elements (`int`, `wchar_t`) have no byte view yet and are refused. A local initialised from such a parameter (`const unsigned char *s = m;`) is the array itself, so `s[n]` and `s + n` work as for a typed array (musl's `memrchr`, `test/spec_int_promotion`).

A local that is another name for a byte array at the other signedness -- `const char *src = _src;` with `_array void *_src` (musl's `swab`), or `const unsigned char *l = (const void *)l0;` with `_array const char *l0` (musl's `strverscmp`) -- can be subscripted, walked and written like the array: a read is the element converted to the local's type, and a write stores the byte with the written value's representation (`test/sign_view_alias`). The same holds in an `_invariant` or `_assert`: `l[i]` there is the array's element converted to `unsigned char` (`test/sign_view_spec`).

Inside a loop body, an `if` one of whose branches always leaves (`return`, `break`, `continue`, `goto`) is followed by the rest of the block only on its other branch, so the code after it knows the condition: `if (!*s || *s == c) return s; ...` (musl's `strchrnul`) continues with `*s != 0 && *s != c` (`test/if_exit_rest`).

A loop's condition runs before each iteration, so a pointer it advances (`while ((*d++ = *s++))`, musl's `wcscpy`) is written by the loop like one its body advances, and the `_invariant` is what holds before each test of the condition. `test/array_walk_cond` has `wcscpy`.

An argument to an `_array` parameter may point into the middle of an array the caller owns: a walked pointer (`wmemset(d, 0, n)` after `d` was walked), `base + i` of an `_array` parameter (`wcscpy(dest + wcslen(dest), src)`, `wcslen(s + i)`), or `&x[i]` of a local array or array field (`&x[0]` is `x` itself). The caller lends the callee the suffix from that position, whose `_length` is the array's length minus the position, so the callee's `p[k]` is the caller's `a[pos + k]` and `p._length` is `a._length - pos`; the position must be at most the length, which the contract or `_invariant` must give. After the call the caller has the elements before the position unchanged and the callee's post-state of the suffix behind them. The argument must have the array's element type, and two arguments cannot be lent from one array in a single call. `test/array_walk_lend` has musl's `wcsncpy` and `wcscat`.

#### Word-at-a-time access through a byte array

A pointer walked through an `_array` of `char`, `signed char` or `unsigned char` may be cast to a pointer to `uint16_t`, `uint32_t`, `uint64_t` or `size_t` (directly or through `void *`: `w = (const void *)s`, `s = (const void *)w`, `*(uint32_t *)(s + 4)`). The result is still walked through the same array, and its position is still counted in *bytes*: `w++` moves 8 elements for a `uint64_t *`, and `(const unsigned char *)w - s` is its position. `*w = v` and reads of `*w` access the `W` elements at that position as one integer, in the target's byte order (little-endian): byte `j` of the value is element `pos + j`, stated as `word_byte W x j == x / pow2 (8*j) % 256` (`Pulse.Lib.C.Palow.Word`). This is proved from the byte model, not assumed. The access needs `pos + W <= length` and the word's alignment, which the contract or `_invariant` must give: `(uintptr_t)p` in a contract is the pointer's address as an integer, so `(uintptr_t)w % 8 == 0` states it, and a loop test `(uintptr_t)s % 8` establishes it. A word is accessed only as `*w`, not `w[i]`; the pointer must be a walked one (an array parameter the body never reassigns, used directly under a cast, is not).

```c
typedef uint64_t __attribute__((__may_alias__)) word;
void copy_words(_array unsigned char *d, _array const unsigned char *s, size_t n)
  _requires(n <= d._length && n <= s._length && n % 8 == 0)
  _requires((uintptr_t)d % 8 == 0 && (uintptr_t)s % 8 == 0)
  _ensures(_forall(size_t k, k < n ==> d[k] == s[k]))
{
  word *wd = (void *)d;
  const word *ws = (const void *)s;
  for (; n; n -= 8, wd++, ws++)
    _invariant((unsigned char *)wd - d + n == _old(n) && n % 8 == 0 && _old(n) <= d._length)
    _invariant((const unsigned char *)ws - s == (unsigned char *)wd - d)
    _invariant((uintptr_t)wd % 8 == 0 && (uintptr_t)ws % 8 == 0)
    _invariant(_forall(size_t k, k < (unsigned char *)wd - d ==> d[k] == s[k]))
    *wd = *ws;
}
```

**Trusted over-read.** musl's `strlen` reads aligned words until one holds the terminator, and that word may extend past the end of the string. ISO C leaves this undefined; it is safe on real hardware only because an aligned word never crosses a page. A word pointer declared `_pal_overread` (`_pal_overread const word *w;`, on a local or a parameter) accepts that argument as an axiom for the reads through it: a word *read* through `w` -- or through `w + i`, `w++` and the like -- needs only its first byte inside the array (`pos < length`) and alignment, and what is known of the value is the bytes that are inside the array (`word_bytes_upto`); nothing is said about the others. Writes are unaffected, and so is every other pointer in the function. The axiom is `Pulse.Lib.C.Palow.Overread.fsti`, an interface with no implementation; through an unmarked pointer the same read must lie inside the array and fails to verify (`test/array_word_overread_bad`). `test/array_word_access` has a `memchr`-like search with an alignment prologue and a word loop, a word copy, `uint32_t` stores, and a `strlen` whose word pointer is `_pal_overread`.

`_ensures(p)` may also be attached to a loop. It states what holds when the loop exits. Without a `break` the loop exits only when the condition is false, and the clause is asserted after the loop. With a `break`, Pulse no longer knows the condition is false on exit, so:

- if the loop body contains no nested loop, PAL mirrors the locals the `_ensures` names in ghost references and states it as the loop's Pulse `ensures`: it is proved at every `break` and at the normal exit;
- otherwise the loop gets `ensures true`, and the `_ensures` must follow from the invariant alone.

```c
while (i < n)
  _invariant(i <= n)
  _ensures(i <= n)            // proved at the `break` and at the normal exit
{
  if (i == limit) { break; }
  i = i + 1;
}
```

A `break` or `continue` that would skip the release of a local declared inside the loop body is not translated; declare such locals before the loop.

For `do { ... } while (cond)`, PAL desugars to `while (first || cond)` with a fresh boolean flag. Use `_do_while_first(name)` to name that flag explicitly when the invariant needs to refer to it, or `_do_while_cond(name)` to name the continuation flag (see `test/do_while/do_while.c`).

### `if` statements

Pulse computes the state after an `if` itself, so an `if` usually needs no annotation. An `_ensures` on an `if` that states ownership (an `_slprop` clause) is the join, and PAL frames in the points-to of every live slot the clause does not name with `$&(x)`.

A pure `_ensures` (anything but `_live`) on an `if` is also emitted as its join. Pulse's own join forgets every fact about a value an arm computed -- a loop inside an arm leaves nothing behind about the locals it moved -- so the clause is what is known after the `if` about the locals the arms write; a local neither arm writes -- by assignment, through a pointer, or by passing it to a parameter that is not `const` -- keeps its value and what is known about it, and a walked pointer keeps its `walk_ok`. In it a local is its value after the `if`, and `_old(x)` is a parameter's entry value:

```c
if (n && *p != c)
  _ensures(p - s + n == _old(n) && _forall(size_t k, k < p - s ==> s[k] != c))
{
  const word *w;
  for (w = (const void *)p; n >= 8 && !has_byte(*w, c); w++, n -= 8) ...;
  p = (const void *)w;
}
```

The contents of a mutable array the arms may write are bound afresh, so restate what is needed about them.

Annotated `if`s nest: one may end an arm of another, or a loop body, and an explicit `_ensures` on an `if` directly before a loop is used as written rather than replaced by the loop's invariant (`test/if_ensures_tail`).

An arm of an annotated `if` may also leave it, by `return` or by a `goto` out of the `if`. The `_ensures` is then the join of the arms that reach its end, and is checked on those arms only; an arm that leaves becomes a Pulse `return` from the rest of the function, and the code after the `if` is translated once, after the join (`test/if_ensures_exit`, `test/if_ensures_exit_bad`). Without an `_ensures`, the code after such an `if` is copied into each arm that reaches the end, so it is checked, and its size counted, once per arm.

A `switch` with an `_ensures` whose case values are constants and whose cases all end in `break`, `return` or `goto` is lowered to a `match`, with the `_ensures` as its join. When a case leaves, the join also keeps the locals no case writes, and knows that a case ending in `return` did not run (a `return` earlier in a case tells it nothing). Only the cases that reach the end of the switch have to leave the same locals and out-parameters initialised; a case that returns may, for example, return before a local is written or write an out-parameter of its own. A case written as a block, `case v: { ...; break; }`, ends in the block's last statement (`test/switch_block_case`, `test/switch_block_case_reject`). A `switch` without an `_ensures` whose cases all end in `break` becomes one `if` per case, on the switch's value alone, and `default` runs if no case did (`test/switch_no_flags`). Any other `switch` becomes one `if` per case, with flags for fall-through and `break`, and each carries the switch's `_ensures` as its join, so a later case starts from it. A case that may leave the switch, by `return` or `goto`, is the exception: its `if` is skipped until the case is reached, where the clause need not hold yet, so it gets no `_ensures` and the code after it is copied as above. The clause is still checked on the cases that reach the end of the switch, and once more at its end if the last case may leave, or is a `default` in a `switch` without `break` (`test/switch_ensures_exit`, `test/switch_ensures_exit_bad`, `test/switch_no_flags`). A case range, `case 1 ... 5:`, is an error (`test/switch_no_flags_reject`).

PAL supplies two joins of its own. An `if` without `_ensures` whose arms write locals and that is directly followed by a loop with pure `_invariant`s gets those invariants as its join, since they are what the loop needs on entry (`test/if_loop_join`). An `if` without `_ensures` with a loop in an arm, followed by nothing but straight-line code ending in `return` (musl's `wmemmove`), has that tail copied into both arms, so there is no join at all (`test/if_loops_tail`).

A conditional with no `if` of its own has nowhere to carry an `_ensures`: a `?:` inside an initializer, for instance, makes the store of the whole initializer a conditional, and each arm writes every field. `_ghost_stmt(pal_next_if requires P ensures Q)` attaches the Pulse clauses `requires P ensures Q` to the next conditional of the lowered body; `P` and `Q` are Pulse, with antiquotation, and both arms must establish `Q`. In those arms, each store of an element into fresh storage of an array of overlay-containing records is followed by a checked step (`Pulse.Lib.C.Palow.ArrayCheckpoint.seal`) that names the array's contents after the write, instead of carrying the update of the contents before it (`test/overlay_array_next_if`). What the step keeps about the new contents is their length and that every slot written so far, in order, is initialised -- not the values written, which would bring the chain of updates back into every later proof. So `Q` can say the array is fully written, but not what it holds. PAL rejects a hint that no conditional follows, a second hint before the first is used, a hint without both clauses, and a hint before an `if` that has its own `_ensures` (`test/next_if_hint_bad`).

### Labels

A label may carry `_ensures` clauses, which hold whenever control reaches it, by a `goto` or by falling through: `finish: _ensures(...)`. PAL checks them at every path into the label, so they accept the same language as `_assert`: array contents of parameters and of locals that alias them, `_length`, quantifiers over memory, `_old(p)[k]` and `_old(p[k])` (`test/label_array_ensures`, after musl's `strlcpy`).

A label that more than one `goto` reaches and whose `_ensures` states more than `_live` is a join, as for a `switch`: the code after it is translated once, and of what the paths into it may change it knows only what the clause says (`test/label_join`). The code after any other label is translated at each `goto` to it, so a `goto` may not leave a block that declares a local when the code after the label declares another of the same name; PAL reports it, and renaming one of them helps (`test/goto_shadow_reject`, `test/goto_shadow`). A local of that block that hides an outer variable is no problem: the code after the label, and the label's `_ensures`, mean the outer one (`test/goto_clause_shadow_reject`).

### Shadowing

A local may have the name of a global, a function, an enumeration constant or a `_let`, and in an `if` arm or a loop body that of a local around it. As in C, the name is the local from its declaration to the end of its block; an annotation means whatever the name means where the annotation stands (`test/local_hides_global`). The generated code calls such a local `x_2`, `x_3` and so on; antiquotations take care of that, and so does raw Pulse that spells a generated name out (`var_x`, `val_x`). The flag of a `_do_while_first` or `_do_while_cond` may not reuse a name that is in scope (`test/do_while_flag_hides_bad`).

A parameter that has the name of a global or a `_let` hides it in the whole function, its contract included, whether or not the function has a body: `_live(g)` and `_old(g)` are the parameter's, and the function is given no access to the global. It is renamed in the generated code in the same way.

A block-scope variable may not shadow a parameter, nor -- in a block other than an `if` arm or a loop body (including a `for` loop's init) -- a local of an enclosing block: PAL does not keep such a block as a scope of its own, so the outer name would mean the inner object after the block ends. Rename the local (`test/shadow_local_bad`).

A local's lifetime is its block's, as in C: once control leaves the block -- by its end, `break`, `continue`, `goto` or `return` -- PAL has given up the ownership of a local whose address was taken, and of a compound literal, so a pointer to it can no longer be dereferenced, passed on as an owned pointer, or used in a clause (`test/block_local_dangling_diag`). Declare the object outside the block when a pointer to it is used after the block. A local whose address is never taken is released at the end of the enclosing function, `if` arm or loop body, which no C code can tell apart. `test/block_local_addr` has the uses that verify.

### Refinements for data types

PAL generates predicates for compound types (`palow.md`). These can be further enriched with user-supplied predicates carried by the type itself:

| annotation                  | when the predicate must hold              |
|-----------------------------|-------------------------------------------|
| `_refine(p)`                | when the value is initialized             |
| `_refine_always(p)`         | always, even when uninitialised           |
| `_refine_uninit(p)`         | only when uninitialised (`_out` parameters) |
| `_refine_value(T v, pred)`  | as `_refine`, for some value `v` of type `T` that `pred` relates to `this` |
| `_refines(p)` (on a field)  | as `_refine`, with the struct's other fields in scope by name |

A refinement does *not* change the runtime representation. A pure refinement is stated as a `pure` conjunct beside the ownership of a value of that type, wherever the contract states that ownership (parameter, pointee, return value), at both ends. A refinement cast to `_slprop` is ownership: it is stated in `requires`, and also in `ensures` unless the parameter is `_consumes`.

`_refine_value(T v, pred)` says that `pred` holds for some `v`. On a parameter, a pointer field, a returned value or a typedef of one, `v` is an argument of the generated contract, which a `_letimpure` accessor can read. On a struct declaration, on a scalar or struct field and on what a pointer parameter points to it is `_exists(T v, pred)`, or `exists* v. pred` when `pred` is ownership, stated wherever a `_refine` in the same place is:

```c
struct _refine_value(uint32_t v, v == this.n && v < 5) small { uint32_t n; };

uint32_t get(struct small *p) _ensures(return < 5) { return p->n; }
```

`T` is a single type name; `v == e` in `pred` spares the solver from having to find `v`. PAL reports an error where a contract holds a refined value but cannot state its `_refine_value`: on the elements of a flexible array member or of an owned buffer, on a member of an `_overlay` union, on a bit-field, on a typedef'd scalar that is the element of an `_array` parameter or the target of an owned pointer field, on an immutable global (except through a field, whose record type has it), and, when it states ownership, on a struct returned by value or in an `_array` (`test/refine_value_struct`, `test/refine_value_struct_bad`, `test/refine_value_struct_diag`).

A refinement on part of a value holds wherever the whole does: on every element of an array field, on a union member while it is the active one, and on a mutable global in the contract of each function that owns it. PAL reports an error if it cannot state one there (`test/refine_parts`, `test/refine_parts_bad`, `test/refine_parts_diag`).

**On a typedef** — the refinement fires for every use of the typedef.

```c
_refine(this._length == 32) typedef _array uint8_t *uds_array;

void f(uds_array a) { ... }
// requires array_pts_to uint8_t_repr 1 (SizeT.v uint8_t_alignof) var_a 1.0R val_a
// requires pure (Seq.length (reveal val_a) == 32)
```

`_refine_always` on a typedef is the form to use when the type also appears in `_out` position, since the refinement then has to hold in the uninit precondition too.

**On a struct declaration** — `this` is the whole record; reach into fields with `this.<field>`. The annotation must be written *after* the `struct` keyword, otherwise clang ignores it.

```c
struct _refine(0 < this.x) simpler { int x; };

void f(struct simpler *s) { ... }
// requires struct_simpler_pts_to var_s 1.0R val_s
// requires pure (0 < Int32.v (reveal val_s).fld_x)
```

`_plain` on a struct declaration suppresses the generated `_own` predicate, which is how a record-level `_refine(_inline_pulse ...)` can replace it outright — see [`test/refine_struct/refine_struct.c`](../test/refine_struct/refine_struct.c):

```c
struct _refine(_inline_pulse (int32_t_pts_to $(this.y) 1.0R $(this.x)))
    _plain selfref { int x; int *y; };
```

Record-level annotations on `union` declarations are not supported yet; use a typedef for those.

**On a field type** — the refinement applies to that field's value; `this` is the field, not the surrounding record. A pure field refinement is also part of the generated record type (`fld_x: v:Int32.t{0 < Int32.v v}`), so every value of the struct satisfies it. A field refinement cast to `_slprop` — typically `Pulse.Lib.C.Palow.FnPtr.is_valid` on a function-pointer field — is stated in the contract of every function holding the struct, and makes calls through the field possible (see `test/fnptr_spec`).

```c
struct s {
    _refine(0 < this) int x;
};
```

### Ghost code

PAL exposes two ghost constructs for proof assistance that have no runtime effect:

- `_ghost_arg(T name)` — extra parameter erased at runtime; usable only in specs and ghost statements.
- `_ghost_stmt(expr)` — Pulse statement executed only during verification (e.g. applying a lemma).

Ghost arguments do not change C function-pointer signatures. Generated
wrappers forward them through erased witnesses. If inference cannot determine
a call's ghost arguments, supply a witness with a ghost statement,
`_ghost_stmt($witness (hide (a, b)));`, immediately before the call, direct
or indirect; the callee's precondition must still hold. Taking a function's address requires no witness.
See `test/func_pointer/func_pointer.c` for examples.

A `_ghost_stmt` runs before the statement after it, and so before that
statement's call evaluates its arguments. A ghost step that consumes what an
argument reads -- a lend that takes away the points-to of `*p`, before
`f(p, *p)` -- has to come between the two. `_ghost_stmt(pal_at_call S)` runs
the Pulse statement `S` there: after the arguments of the next statement's
outermost call are evaluated, in their order, and immediately before the
call. Inside `S`, `$arg(k)` is the call's `k`-th argument (from 0) as it was
passed -- a value, so a pointer argument `&s` is the pointer, not what it
points at -- and the arguments' own calls have all run by then, without `S`.
The next statement must be `f(...);`, `x = f(...);`, `T x = f(...);` or
`return f(...);` with `f` a function PAL calls directly, not a `_pure` one;
a `$witness` for the same call may come between. PAL rejects a hint before
anything else -- a condition, a `switch`, a `&&`/`||`/`?:` operand, a label, an
indirect call -- a hint with no such call after it in its block, a second
hint before the first is used, and `$arg` out of range or outside a hint
(`test/at_call_weaken`, `test/at_call_hint_bad`, `test/at_call_nested_bad`).

Inside an expression, `(_ghost_stmt(S), e)` runs `S` where C evaluates the
comma: in an operand of `&&`, `||` or `?:`, only when that operand is
evaluated, and in a loop condition each time it is evaluated
(`test/ghost_in_expr`). Like a statement-level step, it grants the body
access to the objects it names. Only a plain step can stand there: PAL
refuses a `$witness`, `pal_at_call`, `pal_next_if`, `$activate` or
`$unfold`/`$fold`/`$scattered`/`$gathered`/`$released` step inside an
expression, and a step in the right operand of GNU `a ?: b`, which PAL would
run even when `a` is nonzero. Outside operands C does not evaluate, a
`_ghost_stmt` or `_assert` that cannot run where it stands is refused, not
dropped (`test/ghost_in_expr_refused`).

## Pulse interop

- `_inline_pulse(expr)` — embed a Pulse expression in a spec position. Cast it to `_slprop` (or `(bool)`) to say what it is when that is not clear from context.
- `_include_pulse(Mod, snippet)` — drop a verbatim Pulse block (definitions, lemmas, helpers) into a module `Mod`.
- `_let(sig, body)` / `_let_rec(sig, body)` / `_letimpure(sig, body)` — Pulse-level top-level bindings.
- `_type(name, body)` — Pulse-level type definition.

### Antiquotation

Inside an `_inline_pulse(...)` body — and the spec macros built on it — text is emitted to Pulse **verbatim** after C macro expansion, except that `true`, `false` and `bool` from `<stdbool.h>` and pal.h's `assert` are left as written. PAL refuses a fragment whose comments or parentheses do not balance as F* reads them, or that uses `//` or a ``` ``name`` ```. Antiquotations are the `$`-prefixed forms PAL rewrites into C-level entities (`exists*`, `**`, `pure`, module names, etc. pass through untouched).

| form | emits |
|------|-------|
| `$(expr)`                                 | the **value** of a C expression — variable, `*p`, `x.f`, `_container_of(...)`, `this`, `return`. A pointer's value is its `ptr`, so `int32_t_pts_to $(p) 1.0R v` is about what `p` points at |
| `$&(expr)`                                | the **address** of a C lvalue — a local's storage (`uint32_t_pts_to $&(n) 1.0R v`), or a field's (`$&(s->len)`) |
| `$type(c-type)`                           | the F* type for a C type (`$type(int *)` is `ptr`, `$type(struct s)` is `struct_s`) |
| `$field(Type::f)`                         | a struct field accessor (`fld_f`), or a union field constructor |
| `` $`ident ``                             | `'ident` (an F* implicit / ticked name); in an `exists*` position, a fresh existential of inferred type. Infix: `` pfx$`sfx `` → `pfx'sfx` |
| `$declare(Type id)`                       | nothing — binds `id : Type` in the annotation's scope so a later `$(id)` resolves |
| `$unfold(T)` / `$fold(T)`                 | the ghost step that splits a struct into its fields / joins them again (`struct_T_scatter` / `struct_T_gather`) |
| `$unfold-uninit(T)` / `$fold-uninit(T)`   | the same for uninitialised storage (`struct_T_scatter_uninit` / `struct_T_gather_uninit`) |
| `$unfold(U::f)` / `$fold(U::f)`           | the unfold / fold step for union field `f` |
| `$scattered(struct T) $(p)`               | nothing — says `*p` is already in pieces, as after `T_scatter_uninit`, possibly with fields the body does not write holding values; the body's field writes then fill the rest by address (`write_uninit`), its field reads go by address to the field's own points-to (which must hold a value), and `*p` is gathered only if every field gets written. An array field of a `$scattered` `*p` that the contract or a ghost step holds as storage (an `array_pts_to_uninit` or `maybe_repr` clause naming its `struct_T_offsetof_f`) is at its `maybe` view (`array_pts_to (maybe_repr R esize) ...`): an element write fills that element, and an element read needs it to have been written; one held as values is read as values (`test/scattered_array_field_value`). `$(&p->f)` for a struct-typed field of a `$scattered` `*p` says `p->f` is in pieces inside it |
| `$gathered(struct T) $(p)`                | nothing — the closing form of `$scattered`: says a ghost step has made `*p` whole again, so later accesses focus its fields instead of filling them |
| `$witness <term>`                         | nothing — in a `_ghost_stmt` immediately before a call, `<term>` is the tuple of ghost arguments that instantiates the callee's contract; only the author knows it, so the call site has to say it. Before a direct call it is the erased tuple of the callee's `_ghost_arg`s, in order (`hide 5ul`, `hide (1ul, 2ul)`), or, if it has none, of the `` $`x `` its precondition mentions only inside `pure (...)`s, sorted by name in byte order (uppercase and `_` before lowercase); for two or more, a `hide (...)` tuple of another length is an error; everything else is inferred |
| `$arg(k)`                                 | in a `_ghost_stmt(pal_at_call ...)` only: the `k`-th argument (from 0) of the call the hint runs at, as passed -- for `&s` the pointer |

Notes:

- **Context sensitivity.** A parameter is a value (`var_p`), and a local lives at an address (`loc_x`). `$(x)` of a local in a block / `if` `_ensures` reads it first and substitutes the result; in a `_ghost_stmt` it is the witness of the local's points-to, named once per statement without a read, which may be a ghost value (for example after a loop or a call), so a ghost statement must not pass it to code that runs; in a loop invariant it is the invariant's existential (`inv_x`). Use `$&(x)` to talk about a local's storage.
- **Special names.** `this` (inside `_refine*`, the value being refined; reach fields with `this.f`) and `return` (inside `_ensures`, the returned value).
- **Field accesses are automatic.** PAL focuses a field before reading or writing it and unfocuses afterwards, and scatters / gathers a struct being initialised field by field; `$unfold` / `$fold` are only needed when your own ghost code wants the pieces.
- **Explicit field loans.** An `_assert(_inline_pulse(...))` naming a generated `struct_T_hole_field` selects direct field access for that object. After returning the loan, assert its `struct_T_pts_to` to resume automatic focusing. Both assertions are proof obligations; asserting the whole cannot recover a missing field. The hole may also be your own predicate, in any module, whose unqualified name starts with `struct_T_hole_` (`Loan.struct_packet_hole_lent`, not `Loan.my_struct_packet_hole_lent`): one that leaves out several fields, or holds some at a smaller fraction, selects direct access the same way (`test/native_struct_user_hole`, `test/native_struct_user_hole_bad`).

`test/antiquot/antiquot.c` exercises every form.

## Function attributes

- `_pure` — function has no effects; callable in spec position. Refused on a variadic function. With no body (a prototype or `_pal_admit`), it is a term only if every parameter is a scalar or a struct with no pointer in it, nested structs and array fields included (a union is refused), since `_pure` allows reads; PAL then trusts its result to depend on its arguments only (no reads of globals, or of memory through an integer). A body is a term only if it is one expression (`return`, `if`, locals assigned once) that reads no mutable memory and calls only `_pure` functions. Otherwise it is an ordinary function, and PAL warns at its definition. A `_pure` function whose body `--only-function` leaves out is trusted to be a term, whatever its parameters; no run checks that its body is one. A `_refine` on a parameter is part of its precondition, which every call must meet, in a specification too: `_ensures(return == f(x))` needs the refinement of `x` stated before the call (`_ensures(x < 100 && return == f(x))`), as it needs a `_requires` of `f`. Without a body the contract is assumed, so a function that promises something and has a refinement no term can require (`*this`, `this._length`, `_refine_value`, ownership, a pointer to a refined type) is an ordinary function, which a specification may not call, and is an error if its contract could not state the refinement either. With a body, or without an `_ensures`, the invariants of a struct type are not required of an argument (`test/pure_refine`, `test/pure_refine_bad`, `test/pure_refine_diag`).
- `_total` — the function terminates. Accepted, but currently ignored: function pointers are always the divergent kind (`of_fn_div`, `call_div`).
- `_rec` — recursive (must be paired with `_decreases`).
- `_pal_ignore` — omit a declaration from translation.
- `_pal_admit` — trust a function's contract.
- `_memset_zero` — the function is a `memset(p, 0, n)` wrapper, and calls to it are translated as such (`test/memset`).
- `_pulse_opaque_to_smt` — on a pure global, emit its value `opaque_to_smt`, so that a large initializer is not unfolded by the SMT solver (`test/global_array_tactic`).

## Function aliases

`extern __typeof(old) new __attribute__((__alias__("old")));` (musl's `weak_alias(old, new)`, optionally `__weak__`) makes `new` a second name for the function `old` declared in the same file. Calls to either name are translated. `new` gets `old`'s contract; when only `new` has one (a prepended specification header names the public `stpcpy`, not `__stpcpy`), `old` is verified against it, adopting its parameter annotations such as `_array`. When both have one, they must be the same contract (`test/weak_alias`, `test/weak_alias_bad`). Other linker aliases (`asm` labels, `ifunc`, `weakref`) are refused.

## Ignoring declarations and admitting functions

`_pal_admit` keeps a function's signature and contract but skips translating and
verifying its body. Use it for implementations verified elsewhere or trusted,
including bodies with unsupported constructs such as inline assembly. Callers
use the contract without a proof of the implementation:

```c
_pal_admit
int platform_identity(int x) _ensures(return == x) {
    __asm__ volatile ("" : "+r"(x));
    return x;
}
```

An `asm` statement with an empty template, no output operands and no `goto` labels, such as the compiler barrier `__asm__ __volatile__ ("" : : "r"(d) : "memory")` in musl's `explicit_bzero`, executes nothing; PAL translates it as its input expressions, for their side effects. Any other `asm` statement is unsupported (`test/asm_barrier`).

Contracts on an earlier prototype are retained, including across later
unannotated redeclarations (such as a system header included after a header
of contracts). A redeclaration that states a contract must state all of it:
one that restates only some clauses (`_requires` but not `_ensures`, say) is
reported as having differing specifications. A contract may also be written on
the definition alone; a file translated separately that sees only a prototype
does not check its callers against it, so PAL warns when that prototype is in
another file. `_pal_admit` applies only to functions; `_pal_ignore` takes
precedence if both markers are present.

`_pal_ignore` omits declarations entirely: functions, typedefs, structs/unions,
enums, and variables, including block-scope declarations. Record fields and nested types are not
translated; variable initializers are not translated or evaluated in the model.
Mark the declaration itself, not individual fields.

Attach the marker to the typedef name or the struct/union/enum tag:

```c
typedef long double platform_float _pal_ignore;
struct _pal_ignore platform_state { int signed_bits : 3; };
typedef struct _pal_ignore { long double value; } platform_record _pal_ignore;
```

The typedef and its record are separate declarations: mark both to omit both.

Ignoring a type does not make it opaque. Translated code that uses an ignored
function, type, variable, or field of an ignored record is rejected with an
error at the use (`test/ignore_use`).

For a function with a separate prototype, put `_pal_ignore` on the first
declaration to omit the function entirely. Clang inherits the marker on later
declarations in the same translation unit. Marking only the definition leaves
the earlier prototype translated and is an error; use `_pal_admit` if retaining
that prototype and its contract is intended.

A function definition without an earlier declaration can use `_pal_ignore`
directly. Markers do not retroactively remove earlier declarations, and putting
either marker after a definition is too late to skip its body.

Like a contract, both markers belong to the entity, so every translation unit
that declares it must agree on them: a function admitted in one file but
declared or defined without `_pal_admit` in another is an error, and likewise
for `_pal_ignore` (`test/admit_multifile`). Put the marked declaration in a
shared header (`test/admit_shared_header`).

Both markers are no-ops in ordinary C builds. Clang still parses and type-checks
the source; neither marker hides invalid C.

`test/ignore_functions`, `test/admit_contract`, `test/ignore_declarations`,
`test/ignore_definition`, `test/ignore_use`, `test/admit_multifile`, and
`test/admit_shared_header` exercise these forms.

## Global variables

A global is either **pure** (immutable) or **mutable**, and the two are modeled
very differently. A global is pure when *either*:

- it is annotated `_pure`, or
- it is `const`-qualified — this is implicit, no annotation needed. An
  initializer is *not* required.

A global with no initializer is still pure if it is `const` or `_pure`: with no
initializer anywhere in the translation unit it is a *tentative definition*
(C11 6.9.2p2) and is initialized as if by `0` (6.7.9p10) — arithmetic types to
zero, pointers to null, aggregates field- and element-wise. That zero is the
value the emitted definition takes, so such a global reads as `0` and PAL can
prove it. An incomplete initializer is filled out the same way, so
`const struct point s = {.x = 1};` reads as `{1, 0}`.

```c
_pure uint32_t g_a = 42;      /* pure, explicit  */
const uint32_t g_b = 7;       /* pure, implicit — same treatment as g_a */
const uint32_t g_c;           /* pure: tentative definition, reads as 0 */
uint32_t       g_d = 1;       /* mutable: not const, not _pure */
```

Every global has an address, published as an assumed `ptr` in its module
`Global_g`:

```fstar
assume val addr_var_g : ptr
assume val addr_var_g_not_null : squash (not (is_null addr_var_g))
```

Assuming the address is what C says — a global has one fixed address for the
whole run — and it is why `&g == &g` holds definitionally. `&g` is supported
in any expression position.

### Pure globals

A pure global is also a plain F* value, and every read of it is
**ownership-free**: the read evaluates to `var_g`, with nothing in the
`requires`. A read through `&g` is resolved to the same value:

```fstar
let var_g_b : UInt32.t = 7ul
assume val acquire_var_g_b : unit -> stt_ghost unit emp_inames emp
  (fun _ -> exists* (p: perm). uint32_t_pts_to addr_var_g_b p var_g_b)
```

An array global's value is a `const_seq_with_len [...] N`, indexed with
`Seq.index` (see `test/global_array_tactic`).

Because a pure global is immutable, writing it is rejected (C11 6.5.16p2),
and `_live(g)` is meaningless. If the storage itself is needed — to pass `&g`
to a function that asks for ownership of it — `acquire_var_g ()` hands out an
existentially quantified fraction: reads typecheck, writes (which need `1.0R`)
do not, and it can be acquired any number of times. It is an axiom (the
fraction is part of the one reserved for the global at program start), and it
is never applied automatically:

```c
_ghost_stmt(Global_g.acquire_var_g ());
```

Release it with `drop_` once done. `extern const T g;` without a definition is
a declaration of an object that lives elsewhere, so no value is assumed:
`var_g` is an `assume val`. See `test/addr_global/addr_global.c` and
`test/global_purity`.

### Mutable globals: bring your own permission

A mutable global has no pure value — its contents change — so PAL emits *only*
its address, and no ownership of it. There is deliberately no `acquire`:
handing out ownership of writable storage for free would let two callers each
take full permission and race. Instead the global behaves exactly like a
pointer parameter whose permission the caller supplies — **bring your own
permission**. Every function that touches `g` names the permission in its
contract with `_live(g)`:

```c
uint32_t counter;

void bump(void)
    _requires(_live(counter)) _requires(counter < 100)
    _ensures(_live(counter)) _ensures(counter == _old(counter) + 1)
{
    counter = counter + 1;
}
```

lowers to

```
fn func_bump () (#gval_counter: erased UInt32.t)
  requires uint32_t_pts_to addr_var_counter 1.0R gval_counter
  requires pure (UInt32.v (reveal gval_counter) < 100)
  ensures  exists* (gval_counter': UInt32.t).
             uint32_t_pts_to addr_var_counter 1.0R gval_counter' **
             pure (UInt32.v gval_counter' == UInt32.v (reveal gval_counter) + 1)
```

In spec position `g` reads as the contract's value `gval_g`, and `_old(g)` as
its pre-state value. Ownership threads through calls like any other: a caller
holding `_live(g)` hands it to the callee and gets it back. This holds for a
function with no body, too (defined in another unit): its `_live(g)` is the
same points-to, so its callers give `g` up for the call and know of `g`'s
value afterwards only what its `_ensures` says (`test/global_live_extern_decl`,
`test/global_live_extern_decl_bad`).

The permission has to enter the program somewhere, and that somewhere is the
entrypoint: `main` (or whatever the build treats as one) simply *assumes* it in
its `_requires`. Nothing checks that assumption — it is the model's axiom, the
counterpart of the pure global's `acquire_var_g`. Keep the matching `_ensures`,
or Pulse rejects the function for leaking ownership (`Leftover resources`).

```c
int main(void)
    _requires(_live(x)) _requires(_live(counter))
    _ensures(_live(x)) _ensures(_live(counter))
{ ... }
```

Consequences worth knowing:

- A function that omits `_live(g)` does not fail *silently*: the read or write
  fails to verify for want of the points-to, exactly as for a pointer parameter.
- An initializer on a mutable global is ignored; what the storage holds is
  whatever the supplied permission says it holds. State it in a `_requires` if
  a function depends on it.
- `&g` *is* `addr_var_g`, so writing through a pointer to `g` while holding
  `_live(g)` works.

A mutable **array** global (`T g[N]`, `extern T g[]`) works the same way, with
`_live(g)` standing for the array's ownership:
`array_pts_to T_repr <size> (SizeT.v T_alignof) addr_var_g 1.0R gval_g`. When
`N` is known, `gval_g` is a `s: Seq.seq T { Seq.length s == N }`, so `g[N-1]`
needs no bounds precondition; otherwise state `i < g._length` as for an array
parameter.

See `test/global_mutable/global_mutable.c`,
`test/global_mutable_array/global_mutable_array.c`, and
`test/global_non_const_addr/global_non_const_addr.c` for the address-identity
side.

## See also

- `palow.md` — the memory model: how structs, unions, arrays and pointers are represented.
- `doc/skill.md` — a guide to writing specifications and proofs with PAL.
- `src/pass/emit_palow.rs` — the authoritative lowering when in doubt.
