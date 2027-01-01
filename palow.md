# Palow

*Status: draft / design proposal.*

Palow ("PAL, low-level") is a new, lower-level memory model for PAL.

## Motivation

Currently, we pretend that all memory allocations are typed; i.e. that
`(int*) malloc(sizeof(int))` actually allocates a heap cell of type `int`.
This has a number of unfortunate consequences:

 - We cannot give a specification for `malloc`; this function is a built-in
   special case which pattern-matches on the AST to figure out the type
   (`ExprT::Malloc`, `MallocArray`, `MallocFlex` in `src/ir/mod.rs`).
 - We need annotations to determine the F\* type for a variable, i.e. `_array
   int *` becomes an `array int32_t`, `int *` becomes a `ref int32_t`,
   `_core_ref int *` becomes a `core_ref`, etc.
 - We cannot give a good semantics for type-punning, because unions are
   interpreted as heap cells containing an inductive type.
 - We cannot verify custom allocators.
 - Recursive structs need the `_core_ref` escape hatch purely to break F\*
   module/type dependency cycles and non-terminating ownership predicates
   (see `pulse/Pulse.Lib.C.CoreRef.fsti`). A single non-parametric pointer
   type removes the reason for that escape hatch to exist.

## Design overview

Palow is a **base layer**, not a replacement for the current model. Most
generated code, and essentially all user-written specifications, keep working
with typed points-to predicates; those predicates are now *defined* in terms of
byte-level ownership rather than axiomatized. The byte level is there so that
one *can* peek under the hood — to verify a custom allocator, to justify
type-punning, or to relate two views of the same storage — but ordinary code
never has to.

This is the same layering that VST uses (`memory_block` underneath
`data_at`/`field_at`); see [Related work](#related-work).

Rvalue types stay roughly as they are now: integer types are still native F\*
types like `UInt32.t`, structures are still passed around as inductive types,
etc.

However all pointers are now represented as the `ptr` type, no matter whether
they are arrays/references/etc., and no matter what type they point to.

### Layer 0: pointers and bytes

```fstar
val alloc_id : eqtype

// PNVI-style provenance; see "Provenance" below. `None` is the empty
// provenance, i.e. "not derived from any allocation".
type prov = option alloc_id

noeq type byte = {
  value: option UInt8.t;   // None = uninitialized
  prov:  prov;             // provenance of the pointer this byte came from
}

[@@erasable] type bytes = Seq.seq byte

val ptr : Type0
val null : ptr

// Total byte offset, preserving provenance and wrapping modulo 2^64.
val ( +! ) (a: ptr) (n: SizeT.t) : ptr

val mem_pts_to (a: ptr) (p: perm) (b: bytes) : slprop
```

`bytes` is byte-granular rather than bit-granular. Bitfields are then specified
by bit-twiddling on the containing bytes, which is what
`pulse/Pulse.Lib.C.BitField.fst` already does; making every byte a bit sequence
would make every other proof more expensive to pay for one feature.

Every byte carries provenance, not just a value. This is forced: a pointer
stored to memory and read back has to keep its allocation identity, so
provenance necessarily leaks through `bytes`. It is therefore part of the
design from the start rather than something to retrofit.

Addresses are bounded pointer-sized words, below `Target.addr_limit` (`pow2 64`
or `pow2 32`, see *Target* below). Consequently, total pointer addition must
wrap: `addr_of (a +! n) == (addr_of a + SizeT.v n) % Target.addr_limit`.
An unbounded addition law together with `addr_bound` would prove `False` by
repeatedly adding one, without owning or accessing any memory.
`test/pointer_overflow_bad` rejects that derivation.

The nonwrapping law is a proved lemma, `addr_of_add_nowrap`, with the explicit
premise `addr_of a + SizeT.v n < Target.addr_limit`. Owned byte ranges provide this
premise through `mem_pts_to_fits`; its pointer-word bound is explicit because
`SizeT.fits` is abstract. Forming an out-of-bounds pointer is still permitted
by this model, unlike ISO C, but it provides no ownership or right to access
that address. Alignment transport also accounts for wrapping: C's
power-of-two alignments divide the address space, while an arbitrary
alignment such as 3 need not survive a wrap. The side condition is stated as
`pow2 32 % m == 0`, a closed numeral that does not mention the target, and
`Target.addr_limit_divisible` carries it to either width.

`array_fits` derives the same extent from typed array ownership. Generated
bodies call it for automatically owned, unguarded array parameters; plain
pointers and unopened nullable resources provide no such fact. Stack arrays
export their bound from the checked allocation wrapper. The intrusive-list
adapters similarly derive their enclosing-object bounds by revealing the
owned bytes, rather than relying on an unbounded address formula. The raw
`void *` subtraction examples state their nonwrapping premises explicitly.

Core lemmas that everything else is built on:

```fstar
// Addresses of live storage fit in `size_t`, so offset computations inside an
// object never overflow.
ghost fn mem_pts_to_fits (a: ptr) (#p: perm) (#b: bytes)
  preserves mem_pts_to a p b
  ensures   pure (SZ.fits (addr_of a + len b) /\ addr_of a + len b < T.addr_limit)

ghost fn mem_split (a: ptr) (#p: perm) (#b: bytes) (n: SZ.t { SZ.v n <= len b })
  requires mem_pts_to a p b
  ensures  mem_pts_to a p (slice b 0 (SZ.v n))
  ensures  mem_pts_to (a +! n) p (slice b (SZ.v n) (len b))

ghost fn mem_join (a: ptr) (#p: perm) (#b1 #b2: bytes) (n: SZ.t { SZ.v n == len b1 })
  requires mem_pts_to a p b1
  requires mem_pts_to (a +! n) p b2
  ensures  mem_pts_to a p (append b1 b2)

// Two ranges, at least one of them exclusively owned, cannot overlap -- so
// distinct objects do not alias. Non-aliasing comes from separation rather
// than from provenance, so it holds between two distinct `malloc`s and
// equally between a `malloc`ed block and a local.
[@@allow_ambiguous]
ghost fn mem_pts_to_disjoint (a1 a2: ptr) (#p2: perm) (#b1 #b2: bytes)
  preserves mem_pts_to a1 1.0R b1
  preserves mem_pts_to a2 p2 b2
  requires  pure (len b1 > 0 /\ len b2 > 0)
  ensures   pure (disjoint_ranges a1 (len b1) a2 (len b2))
```

`mem_split`/`mem_join` are what make custom allocators expressible: handing out
a subrange of a large allocation is just splitting the byte-level resource.

### Provenance

We follow **PNVI-ae-udi** (provenance-not-via-integers, with address-exposure
and user disambiguation), the Cerberus model of de-facto C. A pointer is a
concrete address plus a provenance tag:

```fstar
val addr_of (a: ptr) : GTot SizeT.t
val prov_of (a: ptr) : GTot prov

val ptr_ext (a1 a2: ptr)
  : Lemma (requires addr_of a1 == addr_of a2 /\ prov_of a1 == prov_of a2)
          (ensures  a1 == a2)
```

An access through `a` is only valid when `prov_of a` is the allocation whose
footprint contains the accessed range; `mem_pts_to a p b` carries that
invariant. Pointer arithmetic (`+!`) preserves provenance and is only defined
within the allocation's footprint (plus one-past-the-end).

Because provenance lives in the bytes, `ptr_repr` is *definable* rather than
axiomatized: the bytes of a pointer are the target-endian bytes of its address,
each tagged with the pointer's provenance. Reading a pointer back recovers the
provenance when all the covered bytes agree on it, and the empty provenance
otherwise. Writing a non-pointer type sets the provenance of the bytes it
covers to `None`, and `memcpy` transports provenance along with values — which
is what makes a byte-copied pointer still usable.

The "ae" part is an exposure token, which is duplicable and monotonic:

```fstar
val exposed (q: prov) : slprop   // duplicable
val in_footprint (q: prov) (x: nat) : prop

ghost fn expose (a: ptr) (#p: perm) (#b: bytes)
  preserves mem_pts_to a p b
  requires  pure (len b > 0)
  ensures   exposed (prov_of a)

fn ptr_to_uintptr (a: ptr)
  preserves exposed (prov_of a)
  returns   n : SizeT.t
  ensures   pure (SizeT.v n == addr_of a)

fn uintptr_to_ptr (n: SizeT.t) (q: erased prov)
  preserves exposed q
  requires  pure (in_footprint q (SizeT.v n))
  returns   a : ptr
  ensures   pure (addr_of a == SizeT.v n /\ prov_of a == reveal q)
```

Both are indexed by a `prov` rather than an `alloc_id` so that every signature
can be written in terms of `prov_of a` without a `Some?` refinement on the
binder. `exposed None` is harmless: it is `in_footprint` that decides whether an
integer can become a *usable* pointer, and `in_footprint None x` is never
provable, because the only way to establish `in_footprint` is from ownership,
and ownership implies a real allocation.

The "udi" part — the nondeterministic choice among several exposed allocations
that could match an address, resolved by how the resulting pointer is later
used — collapses nicely in a verification setting: the caller supplies `q` as a
ghost argument, which *is* the disambiguation, decided statically instead of
by the semantics.

*Alternatives considered.* A flat concrete-address model (no provenance) is
simpler but accepts programs that clang may miscompile, and does not actually
buy much here since the custom-allocator idioms we care about work under PNVI
too — interior pointers inherit the block's provenance. CompCert's
`block * offset`, with no integer address at all, cannot express the
address-arithmetic idioms real allocators use (alignment by masking, metadata
headers recovered by subtraction).

### Layer 1: per-type representation and points-to

For every C type we generate a bytes-to-value relation and a points-to
predicate:

```fstar
// In general not injective: we represent unions as inductives.
// In general not surjective: padding bytes are unspecified.
val uint32_t_repr (x: UInt32.t) (b: bytes) : prop

// Not unfolding:
// - That would pollute the context.
// - To make !(!x) work, we need to be able to resolve the pointee from the
//   context (via the existing [@@@mkey] / has_pts_to machinery).
let uint32_t_pts_to (a: ptr) (p: perm) (x: UInt32.t) : slprop =
  exists* b. mem_pts_to a p b ** pure (uint32_t_repr x b)
```

Non-injectivity of `*_repr` is fine: Pulse points-to predicates *tend* to be
injective, but nothing relies on it (`slprop_pts_to` is not injective either).
It does mean the usual agreement lemma
(`t_pts_to a p x ** t_pts_to a p y ==> x == y`) is a per-type property, proved
where it holds (scalars) and simply absent where it does not (unions).

The existential over `b` is load-bearing: it is exactly what makes padding
bytes unobservable through the typed view. See
[Aggregates and padding](#aggregates-and-padding).

For a scalar type the existential can be dropped, because the representation is
*unique*: an unsigned integer type with no padding bits has exactly one object
representation per value, so `uint32_t_pts_to a p x` is literally
`mem_pts_to a p (encode 4 None (v x))`. The general existential shape is needed
only where the representation is not unique, i.e. aggregates with padding, and
unions.

We need type-specific read and write operations, e.g.

```fstar
fn uint32_t_read (a: ptr) (#p: perm) (#x: UInt32.t)
  requires uint32_t_pts_to a p x
  returns  y : UInt32.t
  ensures  rewrites_to y x
  ensures  uint32_t_pts_to a p x

fn uint32_t_write (a: ptr) (y: UInt32.t) (#x: UInt32.t)
  requires uint32_t_pts_to a 1.0R x
  ensures  uint32_t_pts_to a 1.0R y
```

The `rewrites_to y x` in the read postcondition is what makes nested
dereferences such as `**x` work: the result of the inner read has to be
definitionally connected to the logical pointee so that the outer read can
resolve its own points-to from the context.

### Sizes, alignments and offsets

`sizeof` also becomes **one definition per C type** rather than a function of
the F\* type:

```fstar
val uint32_t_sizeof : SizeT.t
val uint32_t_alignof : SizeT.t
val struct_S_offsetof_f : SizeT.t
```

This replaces `Pulse.Lib.C.Sizeof.c_sizeof : Type u#a -> t` and `c_alignof`,
which are indexed by the *F\* representation type*. That indexing is not just
stylistically different, it is ambiguous: distinct C types can share an F\*
representation (`int` and an enum with `int` as its compatible type, two
typedefs of a struct, etc.), so `c_sizeof` cannot always give the right answer.
Per-C-type constants have no such problem, and PAL already emits several
definitions per type, so the boilerplate cost is marginal.

For every non-variable-size type we then prove

```fstar
val uint32_t_repr_len (x: UInt32.t) (b: bytes)
  : Lemma (requires uint32_t_repr x b) (ensures len b == uint32_t_sizeof)
```

The concrete values come from clang, so generated `.fst` files are
target-dependent — which is already true today (`long` translates to `int64_t`
on Linux and `int32_t` on Windows), so this is not a new constraint, but it
should be documented.

**Target.** The library itself is not target-dependent.
`Pulse.Lib.C.Palow.Target` declares what it depends on abstractly:

- `little_endian : bool` — `Encoding.encode`/`decode` put the bytes of a
  scalar in that order;
- `ptr_64 : bool` — pointers, `size_t` and `ptrdiff_t` are eight bytes wide
  (LP64/LLP64) or four (ILP32). `ptr_bytes`, `addr_limit` (`pow2 64` or
  `pow2 32`, as a case split so that a fixed target makes it literally the
  bound the machine integer types use), `ptr_sizeof` and `size_t_sizeof` are
  defined from it;
- `max_align : SizeT.t` — `_Alignof(max_align_t)`, one of 8, 16 or 32.

Every library proof holds for all of them (`Target.fst` gives one witness, to
show the interface is satisfiable). Each generated `.fst` then fixes the
target clang reported for the file it parsed:

```fstar
assume Palow_little_endian : Pulse.Lib.C.Palow.Target.little_endian == true
assume Palow_ptr_64 : Pulse.Lib.C.Palow.Target.ptr_64 == true
assume Palow_max_align : FStar.SizeT.v Pulse.Lib.C.Palow.Target.max_align == 16
```

One fact per `assume`, not a conjunction: F* prunes the SMT context to the
facts all of whose symbols a query mentions, so a conjunction would be
invisible to a query about only one of them.

The assumptions are in the implementation only, never the `.fsti`, so they
reach the SMT context of that module's own proofs and not those of anything
checked against its interface. `--portable` leaves them out, and the proofs
must then hold on every target; a layout that involves a pointer-sized field
is then simply not provable, which is the safe failure. The target is chosen
the usual clang way, e.g. a `compile_flags.txt` with `--target=mips-linux-gnu`
(`test/target_big_endian`, 32-bit big-endian) or `--target=i386-linux-gnu`
(`test/target_ilp32`). Linking translation units for different targets is
already refused: the linkage context includes clang's data layout string,
which spells the byte order and the pointer width.

On a 32-bit target, `ptrdiff_t` is `int32_t` and pointer subtraction goes
through `ptr_diff32`; a `uint64_t` converts to `size_t` modulo `pow2 32`.

**Implemented.** The clang frontend records the size, alignment and field
offsets of every named C type (`recordTypeLayout`/`recordFieldOffsets` in
`cpp/impl.cpp`) into `ir::LayoutTable`; `src/layout.rs` derives the size of
every other type structurally. `sizeof(T)` and `_Alignof(T)` now emit a plain
`SizeT` literal, which subsumes the old `c_sizeof_*_pos` axioms (positivity is
a computation) and the `c_sizeof_array` axiom (`sizeof(int[8])` is just `32sz`).
`sizeof` inside inline-Pulse annotations, which `src/hauntedc.rs` parses without
a clang AST at hand, resolves through the same table, so specifications and code
agree by construction.

### Alignment

**Implemented** (milestone 16). Until then Palow modelled no alignment at
all: `uint32_t_alignof` and `struct_S_alignof` were emitted, but they appeared
in no ownership predicate, so nothing anywhere related an object's address to
its type. The gap was not academic. In `test/pool_flex`,

```c
int  *x = pool_alloc(p, sizeof(int));
long *y = pool_alloc(p, sizeof(long));
```

hands out `data + 0` and `data + 4`. On every LP64 target `_Alignof(long)` is
8, so `y` is misaligned, and `*y = *x` is undefined behaviour. The whole
program verified. That was the one place where a Palow proof was *unsound*
with respect to ISO C rather than merely conservative, and it is now closed:
`pool_alloc` rounds up, and the misaligned version no longer goes through.

The pieces are already there: a pointer has a ghost `addr_of`, and the
arithmetic on it is exact (`addr_of_add`). What is missing is a predicate and
the discipline of threading it.

#### The predicate

```fstar
(* `Pulse.Lib.C.Palow.Ptr` *)
let aligned (a: ptr) (n: SZ.t) : prop =
  SZ.v n > 0 /\ addr_of a % SZ.v n == 0
```

A pure prop on the address, not an slprop. Alignment is a property of a
pointer, not a resource: it cannot be consumed, it is not split when ownership
is split, and two holders of a half-permission both have it. Making it an
slprop would mean duplicating and recombining a fact that was never scarce.

Two lemmas carry all of the arithmetic:

```fstar
val aligned_add (a: ptr) (m n: SZ.t)
  : Lemma (requires aligned a m /\ SZ.v n % SZ.v m == 0)
          (ensures  aligned (a +! n) m)

val aligned_divides (a: ptr) (m n: SZ.t)
  : Lemma (requires aligned a m /\ SZ.v n > 0 /\ SZ.v m % SZ.v n == 0)
          (ensures  aligned a n)
```

The first steps to a field or an array element; the second weakens a stronger
guarantee (what `malloc` gives) to the one a particular type needs. Both are
`FStar.Math.Lemmas` one-liners.

#### Where it is carried

Inside the typed points-to, as a conjunct of the predicate itself — so
`uint32_t_pts_to a p x` is defined to include `pure (aligned a uint32_t_alignof)`
and `uint32_t_reveal` hands the fact back along with the bytes. The point is
that *holding an object of type `T` at `a` entails `aligned a T_alignof`*, so
the fact is available wherever it is needed without being passed around, and
every way into typed ownership has to establish it:

| step | alignment |
|---|---|
| `T_claim`, `T_claim_uninit`, `T_conceal` | **requires** `aligned a T_alignof` |
| `T_reveal`, `T_reveal_uninit`, `T_forget` | **ensures** it (free: it was already held) |
| `T_stack_alloc` | **ensures** it, by construction |
| `malloc`, `calloc` | **ensures** `aligned a max_align` |

`max_align` is `_Alignof(max_align_t)` for the target — 16 on x86-64 and
AArch64, 8 on 32-bit MIPS and i386 — which is
exactly C11 7.22.3p1: storage from `malloc` is suitably aligned for any object
type with a fundamental alignment. A `T_claim` on a fresh block then needs
`aligned_divides a max_align T_alignof`, and once the module's target
assumption fixes `max_align`, `16 % 4 == 0` is a literal computation.

Crucially, `mem_pts_to` is **not** touched. Bytes have alignment 1; the
constraint belongs to the typed layer, and keeping the byte layer free of it is
what lets `memcpy`, type punning and a byte-level allocator go on saying
nothing about types. The corollary is the right one: a range obtained by
copying bytes has no alignment until someone proves it, which is precisely the
obligation ISO C imposes on a punning cast.

#### Aggregates and arrays

A struct carries its enclosing alignment in `struct_S_padding`, shared by
the initialized and uninitialized predicates and retained through field
focuses and scatters. Field alignment alone is insufficient: a struct can be
more strictly aligned than its first field, or explicitly more strictly
aligned than all its fields. Both byte-reveal operations return the enclosing
alignment so that the same bytes can be reclaimed without a new assumption.
Each generated struct also gets a lemma

```fstar
let struct_S_field_aligned (a: ptr)
  : Lemma (requires aligned a struct_S_alignof)
          (ensures  aligned a T0_alignof
                    /\ aligned (a +! struct_S_offsetof_f) T1_alignof /\ ...)
  = ()
```

The byte-facing entry points — `struct_S_conceal`,
`struct_S_claim_uninit`, `struct_S_claim_*_flex`, `struct_S_of_elem` — ask the
caller for `aligned a struct_S_alignof`. Every conjunct is
`struct_S_offsetof_f % T_alignof == 0`, a fact about the layout clang gave us,
true by construction and, since both sides are literals, discharged by
computation — which is why the lemma proves by `()`. `unfocus` needs no new
alignment premise: the hole retained the enclosing alignment.

`aggregate_alignment` checks uninitialized and initialized byte round trips
for an 8-byte-aligned byte-array record. `aggregate_alignment_bad_storage`
rejects constructing that record from explicitly misaligned field storage;
the previous field-only predicate incorrectly verified this write.

A **union** is different, because `union_U_pts_to` is stated directly over
`mem_pts_to` rather than over member points-to; there the conjunct really is
carried in the predicate, with a `union_U_member_aligned` lemma for the members
(all at offset zero). The residue `union_U_rest_f` that stays behind while a
member is focused carries the union's alignment, so `unfocus` can give it back
without its caller having to supply it.

A union read can also obtain its live-arm fact from a pure precondition,
including an opaque predicate, not just `_active` syntax or spliced ownership.
The generated focus still requires proof of the C-selected arm's tag.
`union_struct_arms` covers a pure tag predicate and `union_pure_tag_missing`
rejects an unrelated pure precondition that cannot establish the tag.

`array_pts_to` gains the same conjunct at the array's own alignment (the
element's, since C arrays have no padding). `array_focus` at index `i` needs
`aligned (a +! i*esize) T_alignof`, i.e. `(i * esize) % esize == 0`. This is
the one genuinely nonlinear step in the whole design — and it is a single
lemma inside `Pulse.Lib.C.Palow.Array`, paid once, never in generated code.

#### What it costs, and where it shows up

For ordinary code the answer should be **nothing**, because every quantity
involved is a literal. A local, a field of a local, a `malloc`ed object, an
element of an array at a symbolic index — all of these get their alignment from
the table above with no annotation, because the divisibility side conditions
are closed arithmetic on numerals and Z3 computes them. That is the claim to
check, not to assume; see the rollout below.

The obligation becomes *visible* exactly where C says it should:

- a pointer manufactured from an integer through `Pulse.Lib.C.Palow.Expose`
  has whatever alignment its address happens to have, so claiming a type
  through it is the author's obligation;
- a byte range claimed at a type after a `memcpy` likewise;
- and an allocator that carves a block into chunks must say something about
  where its chunks land.

That last one is the interesting case, and it is why `test/pool_flex` is the
right acceptance test.

#### The payoff, and what it does to `pool_flex`

Under this design `pool_flex` **stops verifying**, which is the point. The
`int64_t_claim_uninit` on `(a +! offsetof_data) +! b` needs
`(addr_of a + 16 + SZ.v b) % 8 == 0` with `b` the pool's `begin`, about which
the invariant says nothing but `v b <= v e`. It is unprovable, and no amount of
ghost work makes it provable, because the program is wrong.

The fix is the one a real allocator makes: round up. `pool_alloc` rounds `n`
(or `begin`) up to `max_align`, and `pool_inv` carries
`pure (SZ.v b % SZ.v max_align == 0)`, which `pool_new` establishes at `b == 0`
and each allocation re-establishes. The claim then goes through by
`aligned_divides`. So the test grows one line of C and one conjunct of
invariant, and in exchange it becomes a faithful pool allocator whose proof
says what a pool allocator actually has to guarantee. The `int` case, which is
accidentally correct today, will also then be correct for a reason.

Pinning that down as a regression test rather than a story needs a way to
write a test that *must not* verify, so one landed with this work.
`test/misaligned` carries a `should-fail` file; the
template `Makefile` then requires the F\* run to fail *and* requires every line
of `should-fail` to appear in its output, so a test cannot start failing for
some unrelated reason and still look like it is doing its job. The file there
names `aligned (a +! FStar.SizeT.uint_to_t 1)` and `uint32_t_alignof`.

#### What it cost

The numbers are in "Alignment is cheap except on wide structs" under
"Evaluating the cost". In summary: the census is unchanged, the annotation
overhead is four clauses across three shims plus one mechanical argument in six
test files, and verification is 13% more CPU — but 65% more wall time, because
almost all of the increase lands in the one 69-field struct that was already
the slowest thing in the suite.

One thing had to change in the model to get even that. Written out, `aligned a
n` is `addr_of a % SZ.v n == 0`, and a wide struct's carve holds one of those
per field: nonlinear arithmetic, sixty-nine times over, in every query. So the
divisibility hides behind an `opaque_to_smt` `divides_addr`, and `aligned_add`,
`aligned_divides` and `aligned_field` are the only ways through it. The cost of
that is that nothing about alignment happens by itself any more: a generated
`struct_S_field_aligned` is a list of `aligned_field` calls rather than `()`,
`struct_S_claim_uninit` establishes each field's alignment immediately before
claiming it rather than all of them up front (which is worth a factor of two on
its own), and a hand-written shim that steps a pointer has to call
`aligned_add`. That last one is the only part a user of PAL sees.

Refinement and ownership wrappers do not change alignment. Field planning and
`_Alignof` look through them rather than falling back to the wrapped type's
size. `struct_pointee_refine` covers a nested refined record and the alignment
of refined record and array typedefs.

#### Open questions

- **`_Alignas` and over-aligned types.** `_Alignas(64) struct S` raises
  `struct_S_alignof`; nothing in the design cares, since the alignment is read
  from clang. But `malloc` does *not* guarantee it, so claiming such a type on
  `malloc`ed storage should fail — correctly — and `aligned_alloc` needs a
  model. Worth doing, since it is the only way to write the program at all.
- **Packed structs.** A packed struct keeps C's alignment. A scalar or
  pointer field that this alignment leaves misaligned is owned at the byte
  level and accessed through an aligned temporary (entry 35). A misaligned
  array or nested-struct field, or a bit-field in a packed struct, would need
  unaligned versions of its whole ownership, so such a struct is still
  skipped.
- **`char` access is free.** `uint8_t_alignof` is `1sz` and `aligned a 1sz` is
  `addr_of a % 1 == 0`, which is trivially true, so no byte-level code pays
  anything. This is not an accident, and it is the reason the byte layer can
  stay alignment-free.
- **Should `freeable` carry it?** `free` requires a pointer from `malloc`, and
  `freeable` already pins that down; adding alignment to it would be
  redundant. Leaving it out.
- **Null.** `addr_of null == 0`, so `aligned null n` holds for every `n`. That
  is harmless — you still cannot claim anything at `null`, because there is no
  `mem_pts_to` for it — and it keeps `unless_null` proofs from needing a case
  split.

### Permissions

Fractional permissions apply to whole objects, not to individual bytes:
`mem_pts_to a p b` carries a single `p` for the entire range. To get different
fractions for different parts of a structure, split the permission on the
*structure* into permissions on its *fields* (as today, and as VST's `field_at`
does), not into per-byte fractions.

### Allocation

`freeable` stays largely as it is, but must record how much memory is being
returned, since the pointer no longer carries a type:

```fstar
val freeable (a: ptr) (n: SizeT.t) : slprop

fn malloc (n: SizeT.t)
  returns  a : ptr
  ensures  (if is_null a then emp
            else exists* b. mem_pts_to a 1.0R b ** freeable a n ** pure (len b == n))

fn free (a: ptr) (#n: SizeT.t) (#b: bytes)
  requires freeable a n ** mem_pts_to a 1.0R b ** pure (len b == n)
```

With this, `malloc` is an ordinary function with an ordinary specification, and
the `Malloc`/`MallocArray`/`MallocFlex` IR nodes and their emit-time special
cases can be deleted. A custom `xmalloc` is specified by writing the same
postcondition.

`freeable` does **not** split. A pool allocator that carves a block into
chunks hands out its own `pool_freeable` predicate instead, which is what stops
a caller from passing a `pool_malloc`'d pointer to `free`. Keeping the two
predicates distinct is a feature, not a limitation.

### Local variables

Local variables get per-type stack allocation and deallocation functions,
paired with `defer` to ensure they don't escape:

```fstar
fn uint32_t_stack_alloc ()
  returns  a : ptr
  ensures  uint32_t_pts_to_uninit a ** pure (not (is_null a))

fn uint32_t_stack_free (a: ptr)
  requires uint32_t_pts_to_uninit a
```

A local's address is never null in C, and the allocation says so as a pure
fact. It follows from the ownership the allocation hands back
(`mem_pts_to_not_null`), but stating it once there keeps it in scope for the
rest of the body, so `&local` passed to a callee whose contract requires a
non-null pointer needs no proof step (`test/local_not_null`). The generated
struct and union `_stack_alloc` wrappers and `array_stack_alloc` export it too,
from `mem_stack_alloc`.

There is deliberately no token pairing an allocation with its deallocator, the
same design Pulse's own `let mut` uses. Passing a `malloc`ed pointer to
`uint32_t_stack_free` would be wrong, but PAL controls the translation and
never emits it, so the token would cost ownership bookkeeping everywhere to
rule out a program we do not generate.

We deliberately do *not* fall back to Pulse locals for the non-address-taken
cases: they behave quite differently, and having two kinds of local in the
translator would be a permanent source of special cases. With dedicated
per-type stack alloc/free the performance impact should be small; if it isn't,
the right fix is upstream in Pulse rather than a second local-variable
mechanism here.

### Aggregates and padding

A structure's `*_repr` decomposes into its fields' `*_repr`s at the
clang-computed offsets, with the padding bytes left unconstrained:

```fstar
// struct S { uint32_t f; uint8_t g; };  // sizeof 8, offsetof g = 4
val struct_S_repr_intro (x: struct_S) (b bf bg bpad: bytes)
  : Lemma (requires b == bf @| bg @| bpad /\
                    uint32_t_repr x.f bf /\ uint8_t_repr x.g bg)
          (ensures struct_S_repr x b)
```

and correspondingly a ghost split/join pair taking `struct_S_pts_to a p x` to
`uint32_t_pts_to a p x.f ** uint8_t_pts_to (a +! 4sz) p x.g ** mem_pts_to (a +! 5sz) p pad`.

Two consequences worth stating explicitly:

- **Writing an aggregate havocs its padding.** C leaves padding bytes
  unspecified after a struct assignment, and the model matches that for free:
  since `struct_S_pts_to` only asserts that *some* `b` represents `x`, nothing
  about the padding survives a write. Code that stashes data in padding bytes
  and expects it to survive a whole-struct assignment will not verify — which
  is correct.
- **Unions** are represented as inductives, as today, so `*_repr` for a union
  relates one value to the bytes of whichever member it holds. This is where
  non-injectivity comes from, and it is what makes type-punning expressible:
  the same bytes may be related to several union values.

### Arrays

An array of `n` elements of type `t` is a combinator over the element's
representation, with stride `t_sizeof`:

```fstar
let array_repr (t_repr: 'a -> bytes -> prop) (t_sizeof: SizeT.t)
               (xs: Seq.seq 'a) (b: bytes) : prop =
  len b == t_sizeof *! len xs /\
  (forall (i: nat). i < Seq.length xs ==>
     t_repr (Seq.index xs i) (slice b (t_sizeof *! i) (t_sizeof *! (i + 1))))
```

so we do not need a per-array-type axiomatization, and the existing
`mem_split`/`mem_join` give array splitting for free. Flexible array members —
today a dedicated `MallocFlex` special case — become an ordinary struct
followed by an `array_repr` chunk, with no special support in the translator.

A `_refine` on a struct declaration is a fact about every value of the struct,
so an `_array` of it carries the fact for every element. The struct's module
names the value-level refinement `struct_X__refine (x: struct_X) : prop`, and a
contract (or a loop invariant that rebinds the array's sequence) states
`seq_forall struct_X__refine xs` beside the array's points-to. `seq_forall` is
opaque to SMT; `Pulse.Lib.C.Palow.Array` exposes it through patterned lemmas
that fire on a concrete read (`Seq.index xs i`) and on the sequences the array
operations build (`Seq.upd`, `Seq.slice`, `Seq.append`, `Seq.create`). A
`_nullable` array states it under `not (is_null p) ==>`. An `_out` array has no
elements on entry, so it carries the fact only in its postcondition: the
function leaves through `array_somes_forall`, which asks every cell to hold a
value satisfying the refinement (a loop that fills the array says so in its
invariant, e.g. `_forall(size_t j, j < i ==> a[j].v < 100)`) and gives back
`seq_forall` of the sequence it claims. A struct refinement that states
ownership, or is otherwise not a proposition about the value (one calling a
`_pure` C function, today), cannot be spread over a sequence, and an array of
such a struct is refused rather than given a weaker contract.

### Effective types

C's effective-type rules (C11 6.5p6-7) are what license a compiler's
type-based alias analysis. Ignoring them is *permissive*: we would verify
programs that clang may miscompile. Since ignoring them never blocks a
verification, this can be staged last — but the design should reserve room for
it now, because retrofitting an index onto `mem_pts_to` later is disruptive.

Proposal: carry a per-byte effective-type map alongside the bytes.

```fstar
type ctype =                         // generated descriptors, one per C type
  | TScalar of scalar
  | TStruct of string & nat & list (nat & ctype)   // tag, size, members
  | TUnion  of string & nat & list (nat & ctype)
  | TArr    of ctype & nat

noeq type etype_entry = {
  ty:    ctype;   // the type of the object living here
  off:   SizeT.t; // this byte's offset within that object
  fixed: bool;    // true for declared objects, false for allocated storage
}

type etypes = Seq.seq (option etype_entry)   // None = no effective type yet

val mem_pts_to (a: ptr) (p: perm) (b: bytes) (e: etypes) : slprop
```

Access rules:

- **Read at type `t`** requires every covered entry to be *compatible* with
  `t`, where `compatible` holds if the entry is `None`, or `t` is a character
  type, or `t` is the type of the subobject of `entry.ty` at `entry.off`
  (which covers the union case: accessing any member of a union object is
  permitted, and this is precisely what makes acceptance test 2 go through).
- **Write at type `t`** requires the same, and *sets* the entries to `t` when
  they are `None` or `fixed = false` (allocated storage takes its effective
  type from the last store); accesses through a character type do not change
  the effective type.
- **`memcpy` and character-wise copies** transport the entries along with the
  bytes, matching the C rule that a byte-copied object inherits the source's
  effective type.
- Declared objects (`fixed = true`) get their entries at allocation and keep
  them for their lifetime.

**Implemented, in two of three stages.**

*Stage 1 -- the rules.* `Pulse.Lib.C.Palow.Etype` defines the vocabulary and
the access rules, and proves the facts that decide whether they are usable:
reading a `uint32_t` out of a `union U` object is allowed at *both* member
offsets (so acceptance test 2 survives), a struct member is readable at its
own offset, a struct is *not* compatible with a union of the same shape, an
array is readable element by element, and reading a pointer out of storage
whose last store was an integer is not allowed.

*Stage 2 -- the descriptors.* A descriptor has to be something the emitter can
write, which rules out a closed enumeration with one constructor per C type:
`ctype` is a tree, and a struct descriptor carries its tag, its size, and its
members with their offsets. The tag is in the constructor because C compares
types by tag, not by shape -- two structs with identical layouts are different
types, and `struct_not_union` above is the same point for the struct/union
distinction. Unions reuse the member list with every offset zero, which is
both the right layout and the reason every member of a union is readable.

Every type in the model now has a descriptor (`uint32_t_ctype`,
`struct_S_ctype`, ...), and the emitter writes one per generated struct and
union, composed out of its members':

```fstar
let struct_stru_ctype : ET.ctype =
  ET.TStruct "struct_stru" 8 [(0, int8_t_ctype); (4, union_ab_ctype)]
```

Two cases are worth naming. `int8_t` and `uint8_t` are `signed char` and
`unsigned char` -- *character types*, which may alias anything -- so both get
`TScalar SChar` rather than distinct 8-bit descriptors. And a flexible array
member is omitted from its struct's descriptor: it has no size, so it is not
part of the type, and the storage past the last real member is typed by
whatever is stored into it. Emitting the descriptors changed no proof and cost
nothing measurable: the census is unchanged at 1104/1082/0/22/0.

*Stage 3 -- enforcement* is not done. See below.

Layer 0 carries the index on the *primitive* points-to, `mem_pts_to_at`, and
ties the index-free one to it by an slprop equality:

```fstar
val mem_pts_to_at ([@@@mkey] a: ptr) (p: perm) (b: bytes) (e: Etype.etypes) : slprop
val mem_pts_to    ([@@@mkey] a: ptr) (p: perm) (b: bytes) : slprop

val mem_pts_to_at_eq (a: ptr) (p: perm) (b: bytes)
  : Lemma (mem_pts_to a p b ==
           (exists* e. mem_pts_to_at a p b e ** pure (Etype.elen e == len b)))
```

The first cut had these as two *independent* abstract predicates joined by a
`mem_recall`/`mem_forget` ghost pair, and that is unsound as an enforcement
mechanism. The mistake is a natural one, so it is worth saying exactly where it
goes wrong. Hiding an index behind an existential is fine on its own: you hold
a resource, and eliminating the existential hands back the index you actually
have. But a `forget`/`recall` pair between two *unrelated* predicates is not
hiding, it is erasure -- forget the index, recall a fresh unconstrained one,
and every constraint on it is gone. In particular `fixed` is gone, so a
declared object could be laundered into allocated storage and then retyped,
which is precisely the thing effective types exist to forbid.

An equality cannot be used that way, because it does not let the two sides
drift apart; and `mem_pts_to_at_injective` (the index analogue of the existing
`mem_pts_to_injective`) says the bytes at an address determine their index, so
eliminating the existential gives you *the* index rather than merely *an*
index.

An equality rather than a `let` definition, which would be the obvious
encoding, for a practical reason worth recording: Pulse's frame matcher keys on
the head symbol of a `val`, and `[@@@mkey]` on a `let` binder does not have the
same effect. Making `mem_pts_to` a definition rebuilt the model cleanly but
pushed `test/fnptr_slprop_spec` into an SMT timeout on a goal as simple as
`slice b 0 16 == b`, because matching had become unification. The equality
keeps the matcher exactly as it was: the whole suite is unchanged.

`mem_split` and `mem_join` are now consequences of `mem_split_at` and
`mem_join_at` rather than independent assumptions, and are stated separately
only because layer 0 has no implementation module to derive them in.

In this first cut the index is still not *enforced*: no layer-1 predicate
constrains it, so no existing proof changes.

#### What enforcement will cost

Switching it on is the disruptive part, and the shape is now clear. The index
is state, so the fact that these bytes are accessible at type `T` cannot be a
duplicable side condition -- it has to live inside `T_pts_to`. But it need not
live there *precisely*: the typed layer never needs to know the index, only
that `read_ok e T_ctype` holds of it. That predicate is established once, by
`T_claim`, and preserved by every `T`-write, so each typed points-to grows one
existential and one `pure` conjunct:

```fstar
let uint32_t_pts_to a p x =
  exists* b e. mem_pts_to_at a p b e
            ** pure (uint32_t_repr x b /\ read_ok e uint32_t_ctype /\ aligned a uint32_t_alignof)
```

Since every `T_pts_to` is abstract, that existential is not exposed: what
changes is what `T_reveal` and `T_conceal` say, and the fact that they hand
out `mem_pts_to_at` rather than `mem_pts_to`. That is the churn -- every
byte-facing step in the aggregate, array and union machinery has to use the
index-carrying split and join.

Where the rule bites is *re-typing*. Fresh `malloc` storage has an all-`None`
index, which satisfies `read_ok` at every type, so claiming it costs nothing.
Once it has been written at `uint32_t`, claiming the same bytes at another
type fails -- which is the point. C allows the retype, so it has to be
available, but only as an explicit ghost step on full permission
(`mem_store_etypes`), which is exactly right: you cannot retype storage you
share, and it has no effect on a declared object, whose store is undefined
behaviour rather than a retype.

#### How fine is the index?

A per-byte index invites a second worry: if each byte's entry moves
independently, can a write through one member of a struct demote the struct?
Take an allocated `struct T { uint32_t y, z; }`, focus `y`, and store a
`uint32_t` through it. If that store relabelled bytes 0-3 as a standalone
`uint32_t` object, the struct would no longer read back as a struct -- which is
not what C says, and would make the model unusable for exactly the
field-at-a-time reasoning the rest of Palow is built on.

The fix is in the store rule: **a byte is relabelled only if its current type
does not already license the store.**

```fstar
let store_entry (en: option etype_entry) (u: ctype) (k: nat) : option etype_entry =
  match en with
  | Some e0 -> if e0.fixed || access_ok e0.ty (e0.off - k) u then Some e0
               else Some ({ ty = u; off = k; fixed = false })
  | None -> Some ({ ty = u; off = k; fixed = false })
```

`access_ok struct_T_ctype 0 uint32_t_ctype` already holds, so the member store
is a no-op on the index and the struct survives (`member_store_keeps_object`).
Writing a `struct S` over storage that held a `struct T` is *not* licensed, so
that store does move the index (`retype_allocated`) -- which is the case 6.5p6
is actually about, and is legal C on allocated storage. A declared object is
never relabelled either way (`retype_declared`). Fresh `None` storage is always
relabelled, which is what keeps `no_int_to_ptr_pun` true.

That also settles the related question of whether a `struct T` permission can
be laundered into a `struct S` one. It can -- but only by a store of a whole
`struct S`, which needs full permission over all of the bytes at once, because
claiming the result requires `read_ok` at `struct_S_ctype` over the joined
range and no partial relabelling gets you there. Retyping half a struct is
permitted, safe, and lossy: you get a well-typed half and you can no longer
reconstitute the struct. That is also what C gives you.

Making this work required `access_ok` to be a `bool` rather than a `prop`, so
it can be the test in that `if`. That is the better choice anyway: descriptors
are closed terms, so every instance *computes* instead of asking the solver to
reason about the recursion.

#### Where the index has to be visible

Two questions decide how disruptive enforcement is. Packaging the index
behind an existential — either in `mem_pts_to` or inside a typed points-to —
raises the first: if the index is existentially quantified, what is being
enforced? And if it is *not* packaged, does it have to be threaded through
every aggregate predicate and every focus lemma?

The answer to the first is that the two existentials do different jobs.
`mem_pts_to_at_eq` is about *soundness of the packaging*, not enforcement: it
says you cannot forge an index, and it lets type-agnostic code — padding,
allocation, the byte-level split and join — stay on `mem_pts_to` unchanged. It
enforces nothing by itself. Enforcement lives in the *typed* predicates, whose
invariant is `read_ok e t_ctype` for the index they hold; the existential does
not weaken that, because `t_pts_to` is abstract and the only way to obtain one
is through a rule that establishes the invariant. What the existential does
cost is *transport*: a step that hands bytes out as `mem_pts_to` and takes them
back has lost the fact, because the index it gets back is quantified afresh.

The answer to the second turns on one lemma, which is now proved:

```fstar
val access_ok_trans (ty: ctype) (d: int) (s: ctype) (off: int) (fld: ctype)
  : Lemma (requires access_ok ty d s /\ access_ok s off fld)
          (ensures  access_ok ty (d + off) fld)
```

`access_ok` composes. A struct's bytes are labelled with the *struct's* type,
so reading one member is an access at a type the byte's own label never
mentions; composition is what turns "these bytes hold a `struct S`" into
"these four of them may be read as a `uint32_t`". `read_ok_slice` packages it:
an index that licenses a read at `s` licenses a read of `s`'s member at that
member's offset. So field claims are justified from the *enclosing* object's
index, and **no aggregate predicate and no focus lemma has to carry one**.

Proving it required tightening `access_ok`: an access has to *fit* inside the
object it is an access to. Without the bound, the character rule licensed a
byte access at any offset whatsoever — including outside the object — and
composition failed. The bound is right independently; it was simply missing.

The converse does not hold, and that is what fixes the remaining threading.
`fields_dont_make_a_struct` exhibits two standalone `uint32_t` objects side by
side: each licenses a `uint32_t` read, together they occupy exactly the bytes
of a `struct T { uint32_t y, z; }`, and they are not one. An aggregate's index
is strictly more than the conjunction of its fields', so it cannot be dropped
at the aggregate boundary and rebuilt from the fields.

Putting the two together: the index must be named at the bytes-to-object
boundary — `t_conceal`, `struct_S_claim_uninit`, `_claim_*_flex`, `_of_elem`,
which take `mem_pts_to_at` rather than `mem_pts_to` — and nowhere else. That is
the same small set of entry points that already carries `aligned a
struct_S_alignof`, and for the same reason: it is where an object is made out
of storage. Everything above it (the predicates, the focus and unfocus
machinery, `unless_null`, the generated contracts) is untouched.

#### What to watch

Cost. A per-byte `Seq` index is the same shape as the per-field alignment
facts, which turned out to be the most expensive thing in the model on wide
structs; the mitigation is likely to be the same, keeping the index out of the
solver's reach behind an opaque `read_ok`.

The reason to do this before the translator port rather than after is that it
is the one change to layer 0 that cannot be made cheaply later -- adding an
index to `mem_pts_to` touches every module in the stack.

## Consequences for the translator

- `_core_ref` disappears. Its only purpose is to break type- and
  predicate-level cycles for recursive structs; a non-parametric `ptr` has no
  cycles to break.
- `_array` / `_arrayptr` no longer change the F\* *type* of a variable (it is
  `ptr` either way), only which points-to predicate a specification mentions.
  This removes the type-mismatch class of errors that pointer-kind inference in
  `src/pass/elab.rs` exists to avoid.
- `ExprT::Malloc`, `MallocArray` and `MallocFlex` and their emit special cases
  are deleted.
- `Pulse.Lib.C.Sizeof` (F\*-type-indexed) is replaced by per-C-type constants.
  **Done:** the module is gone, and `sizeof`/`_Alignof` translate to literals.

## Open questions

 - How much of the proof cost of the extra indirection can be hidden? The
   typed layer should be close to as cheap to use as today's axiomatized
   `pts_to`; where it isn't, the preferred fix is upstream in Pulse.
 - Variable-length arrays and variably-modified types: does `*_sizeof` need to
   become a function in some cases?
 - How much of PNVI-ae-udi do we need up front? Provenance in `bytes` and on
   `ptr` is required from day one; the `exposed` machinery is only needed once
   we translate `uintptr_t` round-trips.
 - `volatile`, `restrict`, `const`, and atomics are out of scope for now.

## Related work

| System | Pointer model | Bytes | Effective types | Layering |
| --- | --- | --- | --- | --- |
| CompCert (Leroy & Blazy, JAR 2008) | `block * offset` | `Undef \| Byte \| Fragment` | no | flat |
| CH₂O (Krebbers, 2015) | provenance + memory trees | bit-level, with pointer bits | yes, via union tags | flat |
| Cerberus / PNVI (Memarian et al., POPL 2019) | provenance, several variants | byte + provenance | partially | flat |
| VIP (Lepigre et al., POPL 2022) | address + "exposed" discipline | bytes | no | tailored to allocator idioms |
| VST (Appel et al.) | CompCert's | CompCert's | no | `memory_block` → `data_at`/`field_at` |
| RefinedC (Sammler et al., PLDI 2021) | Caesium (CompCert-like) | bytes | no | layout types → refined ownership types |
| Low\* / Pulse (today) | typed, parametric `ref a` | none | n/a | flat, typed only |
| **Palow** | PNVI-ae-udi | `option UInt8.t` + provenance | staged, see above | `mem_pts_to` → `t_pts_to` |

The closest fit is **VST**: `memory_block sh n p` underneath
`data_at sh t v p`, with `field_at` for field-granular shares, is almost
exactly the `mem_pts_to` / `t_pts_to` / struct-split structure proposed here,
and is good evidence that the layering scales to real programs.

**Cerberus/PNVI** is the model we adopt. **VIP** is the most relevant point of
comparison for the custom-allocator acceptance test: it was designed
specifically to verify real-world C idioms involving integer-pointer casts, and
is a useful sanity check on whether our `exposed` discipline is ergonomic
enough for the allocator we want to write.

**CH₂O** is the reference for effective types; the proposal above is a
flattened, per-byte version of its memory trees, chosen because our aggregates
are already flattened into `bytes`.

## Acceptance tests

 - **Done.** `malloc` is no longer a special built-in; we can give a spec to a
   custom `xmalloc` function and use it just like `malloc` today.
   `Pulse.Lib.C.Palow.Alloc` is the model side and there are two C tests.
   `test/xmalloc` gives a spec to a *typed* constructor: an allocator and a
   deallocator that are ordinary annotated C functions, and a client that never
   names `malloc` or `free`. `test/xmalloc_generic` is the general form the
   acceptance test asks for,
   ```c
   _ensures(_inline_pulse(Xm.block $(return) $(n)))
   _allocated void *xmalloc(size_t n)
   { void *p = malloc(n); if (p == NULL) { xabort(); } return p; }

   void client(void)
   { int *i = xmalloc(sizeof(int)); *i = 6; (*i)++; free(i); }
   ```
   where `Xm.block a n` is `mem_pts_to a 1.0R (uninit (SizeT.v n)) ** freeable
   a n`. The old model cannot state this contract at all: there a block's
   ownership predicate names the type stored in it, so there is no proposition
   for "`n` bytes, contents unspecified, yours to free" -- the return type would
   have to be `T *` for a `T` the allocator does not know. The client claims
   the bytes at `int` on the spot, and frees them without ever unclaiming at a
   type, because `free` spends `freeable` and bytes.
 - **Done.** We can prove
   ```c
   union { int x; struct { int y; int z; }; } a; a.x = 10;
   int b = a.y; _assert(b == 10);
   ```
   `Pulse.Lib.C.Palow.Union` is the model side and `test/union_pun` is the C.
   No ghost statement turned out to be needed: the step is generated with the
   union.
 - **Done.** We can write a custom allocator that first allocates some number
   of bytes and then hands out pointers into that range, and it is usable just
   like `malloc` today. `Pulse.Lib.C.Palow.Pool` is the model side and
   `test/pool_alloc` is the C. Passing a pool pointer to `free` does not
   verify, but for a simpler reason than anticipated: the pool hands out a bare
   points-to and never an `Alloc.freeable`, which is what `free` spends, so no
   separate `pool_freeable` predicate is needed to rule the call out. Two
   choices made the C work: the pool is *zeroed* rather than uninitialised, so
   a freshly carved chunk can be claimed at a value immediately instead of
   needing an uninitialised points-to the emitter has no way to know about; and
   its sizes are `nat`s rather than `size_t`s, because a contract term is typed
   with none of the `requires` in scope and a refined `SizeT.add` will not
   typecheck there.
 - **Done.** `_core_ref` is deleted, and the recursive-struct tests that motivated it
   still verify.
 - **Done.** We can write `memcpy` between two objects of different types and
   relate the results at both types, including transporting a stored pointer's
   provenance through the copy. `Pulse.Lib.C.Palow.Provenance` is the model
   side and `test/memcpy_transport` is the C. The copy is declared in C with
   the contract the model gives it — the destination ends up holding the
   source's bytes, and nothing about types, pointers or provenance — and both
   results are derived from that alone. This is the test that justifies putting
   provenance in `byte` rather than in the pointer: with an object
   representation of plain `uint8_t`s the copied bytes would determine an
   address but not an allocation, and the dereference at the end of `transport`
   would not be provable.
 - **Partly done.** The existing `test/` suite still verifies. The "no
   annotation churn" half is missed: 41 of the 197 C files carry a
   `#ifdef PALOW` block. That is the honest number to report, and it is the
   main remaining cost of the refactor. Most of those blocks are one of a small
   number of recurring shapes — a `_plain` parameter whose ownership is spliced
   because the two models state it differently, a nullable allocation the old
   model cannot describe, and a ghost step that only one model needs — so the
   figure is a measure of how far apart the two vocabularies are, not of how
   much rewriting a user would face once only one model exists.

## Evaluating the cost

The purpose of this refactor is to evaluate whether a lower-level memory model
is *feasible* for PAL, so the outcome we want is a number, not a pass/fail
gate. An increase in verification time or annotation overhead may well be worth
paying for verifiable custom allocators and a real account of type-punning —
but we should know what we are paying.

### First measurements

Taken when the port had specifications for every function whose types the
model covered and bodies only for straight-line scalar code. They are kept
here because the second round contradicts two of them.

Whole `test/` suite, from a clean cache:

| | current model | Palow (partial) |
| --- | --- | --- |
| wall time | 3 m 54 s (`-j8`) | 2.5 s (`-j256`) |
| CPU time | 23 m 13 s | 2 m 28 s |
| generated modules | 2358 | 158 |
| generated lines | 53 350 | 10 556 |

Two comparable single tests:

| | current model | Palow |
| --- | --- | --- |
| `swap` (1 function) | 1.75 s, 3 modules, 31 lines | 0.70 s, 1 module, 52 lines |
| `issue51_test` (60 functions) | 89.7 s, 137 modules, 1762 lines | 1.34 s, 1 module, 513 lines |

The conclusions drawn at the time were that verification cost is dominated by
module granularity rather than by the memory model — F\* spends 0.65–0.85 s on
a generated module regardless of its contents, and an empty module with no
Pulse in scope still takes 238 ms — and that byte-level reasoning did not show
up as a cost at all. The first still holds. The second was an artefact of
measuring a port that had no aggregate bodies in it.

### Second measurements

Taken at 961 specifications, 903 of them with real bodies. Both columns now
emit one module per declaration and both were run at `-j256` on the same
256-core machine from a clean cache, so the packaging cost that dominated the
first round is paid on both sides and cancels.

| | current model | Palow |
| --- | --- | --- |
| wall time | 1 m 16 s | 6 m 29 s |
| CPU time | 1 h 59 m 45 s | 43 m 30 s |

**Palow uses 2.75x less CPU and 5x more wall time.** The two numbers disagree
because Palow's work is far less evenly spread: the old model's slowest test is
243 s and Palow's is 391 s, but Palow's *second* slowest is 101 s, so at high
parallelism one test sets the wall clock. Per-test, with the same parallelism:

| test | current model | Palow |
| --- | --- | --- |
| `dpe` | 85 s | **391 s** |
| `intrusive_list` | 243 s | 43 s |
| `func_pointer` | 205 s | 101 s |
| `issue51_test` | 103 s | 42 s |
| `merge_specs_multifile` | 81 s | 42 s |
| `sizeof` | 72 s | 40 s |
| `ghost_fnptr` | 59 s | 33 s |
| `switch_stmt` | 58 s | 32 s |
| `global_purity` | 57 s | 34 s |
| `palow_struct` | 41 s | 33 s |

So the shape of the result is: **Palow is about twice as fast as the current
model on everything except wide structs, where it is several times slower.**
That is the answer to the question "Still to measure" asked about aggregates,
and it is worth stating plainly rather than averaging away.

### Wide structs are the cost, and the cost is quadratic

`dpe` is 391 s, and 91% of that is a single generated module,
`Struct__profile_descriptor_t` — the byte-level view of a 69-field struct that
nothing in `dpe` ever uses. Reducing that to a controlled experiment (a struct
of `n` `uint32_t` fields and one function reading the first):

| fields | generated lines | verification |
| --- | --- | --- |
| 5 | 536 | 6 s |
| 20 | 1510 | 20 s |
| 40 | 3670 | 110 s |
| 69 | 8223 | 528 s |

Doubling the field count costs roughly five times as much. Two separate
quadratics produce that, and F\*'s `--timing` separates them cleanly.

The first was in `{sn}_claim_uninit`, which carves raw storage into per-field
cells: 222.9 s of the 69-field module's 528 s. `mem_split` describes its two
halves as `slice` of the chunk it was given, so splitting the same chunk `n`
times leaves the last piece under `n` nested slices — and because the emitter
ran *all* the splits and only then all the claims, the context held all `n` of
those terms at once. Claiming a piece consumes its byte term, so interleaving
the two loops keeps exactly one live at a time. This is purely a reordering of
emitted lines, it changes no proof and no model definition, and it takes
`claim_uninit` on a 40-field struct from 40.7 s to 10.1 s. The same reordering
applies to `{sn}_reveal_uninit`, which runs the carve backwards through
`mem_join` and had the same shape with `append` in place of `slice`. Together
they take the 69-field module from 528 s to 308 s, `dpe` from 694 s to 391 s,
and the whole Palow suite from 11 m 29 s to 6 m 29 s of wall time, with no
change to what is proved.

The second quadratic is still there and is a design question rather than an
oversight. Field focus is stated with one `{sn}_hole_f` slprop per field,
naming the other `n-1` fields, and each of the three ghost functions that use
it has to fold or unfold that slprop. After the reordering fix the 69-field
module spends 232 s of its 308 s in exactly those: 122.6 s in the 69
`unfocus_f`, 55.5 s in `unfocus_read_f` and 53.6 s in `focus_f`, against 28.0 s
now in `claim_uninit`. So the remaining cost is `O(n^2)` in *generated text*,
not just in solver time, and no amount of reordering will move it. Three ways
out suggest themselves, in increasing order of ambition: emit the focus
machinery only for fields something actually focuses; replace the `n`
predicates with one `{sn}_pts_to_except a p x i` indexed by field; or give
layer 2 a generic aggregate description and prove focus once, generically, in
the model. Only the last removes the quadratic from the *text* as well as from
the proof. A struct of more than eight fields now has the proof half of it:
each field's focus is an instance of one lemma (`Pulse.Lib.C.Palow.Focus`),
while its holes still spell out every other field.

None of this touches the scalar layer. The first measurement's claim that
byte-level reasoning is cheap was right about scalars and wrong to generalise:
a `uint32_t` still folds to a single `mem_pts_to` with a concrete `encode` and
costs nothing measurable. It is the aggregate *decomposition* that is
expensive, and it is expensive in proportion to how wide the aggregate is, not
to how many bytes it has.

### Annotation overhead

The suite's C and headers, excluding symlinks and generated output, are 192
files and 14 933 lines, of which 2769 (18.5%) mention a PAL annotation. Because
the port keeps both models building from the same sources, the divergence is
directly countable: **689 lines are compiled only under `PALOW` and 756 only
under the old model.** Palow needs slightly *fewer* annotation lines than the
current model on the same C, at 903 of 961 functions translated.

That number should be read with two cautions. It counts only the tests that
have a divergence at all, and the 27 remaining skipped functions and 38
admitted bodies are concentrated in the tests whose annotations have not been
ported, so the Palow figure will grow as those land. What it does rule out is
the failure mode where a lower-level model needs systematically more
annotation per line of C.

The escape hatch tells the same story. Of 312 `_include_pulse` and
`_inline_pulse` uses, 178 are shared between the two models, 76 are old-model
only and 58 are Palow only — so Palow is not currently buying its coverage by
dropping into hand-written Pulse more often.

### Alignment is cheap except on wide structs

Milestone 16 made every typed points-to carry `aligned a T_alignof`. Both
columns below are the Palow suite alone, from a clean cache, at `-j8` on the
same machine, immediately before and after that change:

| | before alignment | after |
| --- | --- | --- |
| wall time | 7 m 05 s | 11 m 43 s |
| CPU time | 41 m 47 s | 47 m 15 s |

**13% more CPU and 65% more wall time.** The two disagree for the same reason
they did in the second measurements: the wall clock is set by a single module.
`test/dpe`'s 69-field `Struct__profile_descriptor_t` goes from 308 s to 607 s,
and that 299 s is 64% of the whole wall-time increase. Everything else is in
the noise — a synthetic 40-field struct is 110 s before and 100 s after, i.e.
no regression at all at that width.

`--profile_group_by_decl` puts 310 s of the 607 s in `claim_uninit`, the carve
that turns a block of bytes into one cell per field, against 28 s before. This
is the *third* time that function has been the bottleneck, and for the third
variant of the same reason: it is the one place where `n` facts about `n`
fields are all live at once. Two things already helped, and both are in:

- the divisibility behind `aligned` is `opaque_to_smt`, so a context holding
  69 alignment facts holds 69 atoms rather than 69 nonlinear remainders. Before
  this, the same module took 983 s;
- the alignment of each field is established immediately before that field is
  claimed, rather than all at once from `struct_S_field_aligned`. That lemma
  returns a 69-way conjunction, and putting it in the context of all 69 claims
  means splitting it 69 times: 708 s down to 310 s.

What is left is the same quadratic as before, now with one more fact per field
in it. The fix is the same one the focus machinery needs: stop stating `n`
things about `n` fields in a single proof. Emitting a small per-field ghost
function for the claim, so that each field's alignment is derived and consumed
inside its own verification condition and never enters the caller's context,
removes most of it; a struct of more than eight fields is now carved that way.

The annotation overhead is small and, as designed, lands exactly where C says
it should. Four clauses across three shims — `xmalloc_generic`'s block
promises `aligned a max_align`, `pool_alloc`'s promises `aligned a
uint32_t_alignof` and calls `aligned_add` twice, `memcpy_transport`'s `raw`
takes an alignment parameter because copied bytes have none — plus one
mechanical extra argument to `array_pts_to` in six test files, plus
`test/pool_flex` rounding up, which is a bug fix and not overhead.

### Still to measure

 - Z3 queries and rlimit consumed. `--query_stats` reports nothing on a
   successful run in this build, but `--timing` with
   `--profile_group_by_decl` does give per-declaration wall time, and that is
   what the aggregate numbers above are based on.
 - Whether the one-module-per-declaration scheme is paying for itself. It is
   now the dominant cost on both sides for every test that is not
   aggregate-heavy, and it is a choice, not a consequence of either model.
 - The cost of the first two remedies for the focus quadratic.

## Implementation status

Milestone 1 is implemented in `pulse/`, together with enough of milestones 2, 4
and 6 to check that the layering actually works. Everything below verifies as
part of `make -C pulse`.

| Module | Kind | Contents |
| --- | --- | --- |
| `Pulse.Lib.C.Palow.Bytes` | proved | `alloc_id`, `prov`, `byte`, `bytes`, `uninit`/`zeroed`, `strip_prov`, slice/append lemmas |
| `Pulse.Lib.C.Palow.Ptr` | axiomatized | `ptr`, `addr_of`, `prov_of`, `ptr_ext`, `( +! )`, `disjoint_ranges` |
| `Pulse.Lib.C.Palow` | axiomatized | `mem_pts_to`, `mem_split`/`mem_join`, disjointness, injectivity, share/gather |
| `Pulse.Lib.C.Palow.Target` | abstract | the target's byte order, assumed per generated module |
| `Pulse.Lib.C.Palow.Encoding` | proved | target-order `encode`/`decode`, round-trip and injectivity |
| `Pulse.Lib.C.Palow.Scalar` | proved | `uint8_t`/`uint32_t`/stored-pointer `*_repr`, `*_pts_to`, `*_sizeof`, agreement, share/gather, reveal/conceal |
| `Pulse.Lib.C.Palow.Nullable` | proved | `unless_null` with its intro/elim pair |
| `Pulse.Lib.C.Palow.Alloc` | axiomatized | `freeable`, `malloc`, `calloc`, `free` |
| `Pulse.Lib.C.Palow.Machine` | axiomatized | typed loads/stores, `memcpy`, stack alloc/free |
| `Pulse.Lib.C.Palow.Expose` | axiomatized | `exposed`, `in_footprint`, `expose`, `ptr_to_uintptr`, `uintptr_to_ptr` |
| `Pulse.Lib.C.Palow.Provenance` | proved | the `uintptr_t` round trip, and `memcpy` transporting a stored pointer |
| `Pulse.Lib.C.Palow.CTypes` | proved | the remaining C scalar types (`_Bool`, `int8_t`..`int64_t`, `uint16_t`, `uint64_t`, `size_t`, `uint8_t`'s derived set) |
| `Pulse.Lib.C.Palow.Examples` | proved | hand-written Palow renditions of programs PAL already translates |
| `Pulse.Lib.C.Palow.Etype` | proved | `ctype`, per-byte effective-type entries, `access_ok`, the store rule, and the union/array/punning theorems |
| `Pulse.Lib.C.Palow.Aggregate` | proved | two structs (with and without padding), field split/join, flexible array members |
| `Pulse.Lib.C.Palow.Array` | proved | generic `array_repr`/`array_pts_to`, split/join, per-element focus |
| `Pulse.Lib.C.Palow.Union` | proved | `union U { uint32_t x; struct T t; }`, member views, the type-punning acceptance test |
| `Pulse.Lib.C.Palow.Pool` | proved | bump allocator handing out `uint32_t`s from a byte range |
| `Pulse.Lib.C.Palow.Refined` | proved | `refined_pts`, a points-to packed with a fact about its value, and its fold/unfold pair |
| `Pulse.Lib.C.Palow.Float` | axiomatized | the injective map from a `float`/`double` to its object representation, and the two conversions between the widths |

Eight results are worth calling out, because they are the ones that would have
sunk the design:

- **Field split/join for a struct with padding is provable from `mem_split` and
  `mem_join` alone.** PAL can therefore *generate* these lemmas per struct
  rather than axiomatizing an ownership predicate per struct as it does today.
- **The bump allocator needs no new axioms.** `pool_alloc_uint32` is an
  ordinary Pulse function; its proof is "split the remaining range at four
  bytes, keep the tail in the invariant, claim the head". Under the current
  model the program cannot even be stated. Note also that the pool hands out
  bare `uint32_t_pts_to_uninit` and never `Alloc.freeable`, so calling `free`
  on a chunk is unprovable -- which is precisely why `freeable` does not split.
- **Type punning through a union verifies.** Acceptance test 2 is an ordinary
  Pulse program: store through `.x`, load through `.y`, and the value survives.
  Two variants are proved, one where the union's trailing bytes are never
  initialized (so `.z` is not readable, but `.y` is) and one where the union
  really holds its struct member. Nothing about it is union-specific machinery;
  both members name the same bytes, so both member views produce the same
  resource at the same address.
- **Arrays need no per-type definitions at all.** `array_repr` is a combinator
  over the element's own `t_repr` and size, so PAL emits nothing for `T[N]`,
  and `array_focus` -- ownership of `a[i]` at `a + sizeof(T) * i` -- is two
  `mem_split`s. Flexible array members fall out as a struct predicate
  conjoined with an `array_pts_to` at the header's size, with no `MallocFlex`
  special case and no ghost length field pinned inside the record.
- **`ptr_repr` is a definition, not an axiom.** A stored pointer's object
  representation is the target-order bytes of its address, each tagged with
  the pointer's provenance. Injectivity (a stored pointer is recovered exactly,
  provenance included) and the fact that an integer store destroys it (integer
  representations are provenance-free) are then both consequences of that one
  definition rather than two separate assumptions.
- **`memcpy` transports provenance for free.** Its specification says only that
  the destination ends up holding the same *bytes*; because bytes carry
  provenance, a pointer copied byte-wise stays dereferenceable, and acceptance
  test 5 is an ordinary Pulse program. Under a model where the object
  representation is a sequence of plain `uint8_t`s this program is not
  provable at all, and no strengthening of `memcpy`'s spec short of adding
  provenance to bytes would make it so.
- **Effective types do not conflict with type punning through a union.** The
  worry was that adding C11 6.5p7 would retract acceptance test 2. It does not:
  the union rule is "every member is accessible at offset 0", so `.x` and
  `.t.z` are both readable, and the proof is by computation. What the rules
  *do* reject is the case they are supposed to reject -- reading a pointer out
  of storage whose last store was an integer.
- **The per-type emission strategy costs about 105 lines per C scalar type,
  and none of it is an axiom.** `Pulse.Lib.C.Palow.CTypes` covers `_Bool`,
  `int8_t` through `int64_t`, `uint16_t` and `uint64_t` in 849 lines, generated
  mechanically from a table of (name, F* type, size, signedness) -- exactly the
  information the translator has. Signed types differ from unsigned ones only
  in composing `Encoding.to_bits`, `_Bool` only in mapping `true`/`false` to
  1/0, and the seven derived resource lemmas are textually identical for every
  type. Every one of the eight type groups verified on the first attempt, which
  is the evidence that mattered: if the derivation had needed per-type
  ingenuity, per-type emission would not be viable.

Milestone 3 is the first change to the translator itself, and it is done: sizes
and alignments no longer go through `Pulse.Lib.C.Sizeof` (deleted) but are taken
from clang and emitted as literals. The plumbing is `ir::LayoutTable` (filled by
`cpp/impl.cpp`), `src/layout.rs` (structural sizing) and `emit_layout_const` in
`src/pass/emit.rs`.

Milestone 7 is done in the model. `Expose` is axiomatized -- exposure is a
property of the machine and its allocator, not of any program -- but the two
theorems that give it content are proved in `Provenance`: the `uintptr_t` round
trip returns the pointer you started with, and `memcpy` preserves a stored
pointer's usability.

Milestone 8 is done for the model: the rules are defined and proved, and layer
0 carries the index, but nothing enforces it yet -- see the effective-types
section for what switching it on costs.

Not yet implemented: the remaining translator changes.
`Machine`, `Alloc` and `Expose` are axiomatized because their operations are
machine primitives, but note that their *specifications* are written entirely
in terms of the derived layer-1 predicates, so they add operations rather than
new facts about memory.

### Unions of one integer type

An `_overlay` union with two or more members that all have the same integer
type, none refined, and no `_owning` member, is that integer: C uses it to rename a field
while keeping the old name for readers, and every member reads the same bytes
the same way. A union that is not `_overlay` is left as it is, since its active
member is a tag that a specification may rely on.
A pass before emission (`collapse_unions`) replaces the union type with the
integer type, `e.m` with `e`, `(U){.m = v}` with `v`, and `e.m._active` with
`true`, so no contract has to say which member is active
(`union_same_type`).

### Overlay unions

An ordinary union is a tagged value: one member is live, and writing another
member forgets everything about the first (`_switch_m` hands out uninit
storage). That is the right model for a choice between alternatives, but not
for a layered request layout, where one object is viewed through several
struct members at once -- a scheduler owns `Generic.Status`, a library owns
`BaseParams.ActivityId`, the request type owns its own parameters -- and each
layer relies on the others' fields, which occupy bytes its own fields do not,
surviving its stores. The tagged model cannot state that a store through
`Params` leaves `BaseParams.ActivityId` unchanged, so such code could not be
verified.

A union declared `_overlay` (`typedef union _overlay _REQ { ... }`,
`#define _overlay __attribute__((annotate("pal-overlay")))` in `pal.h`) is
modelled instead as its bytes:

- `union_U` is `b: bytes{length b == sizeof U}` and `union_U_pts_to a p u` is
  `mem_pts_to a p u` plus alignment. There is no tag.
- Every struct reachable from an overlay union gets a *view* --
  `struct_S_view_ok (b: bytes)` (every leaf's bytes are readable as it) and
  the ghost `struct_S_view b : GTot struct_S` -- with lemmas from
  `Pulse.Lib.C.Palow.Overlay` (`array_view`, `append_overlay`, `plain_split`,
  `plain_sub`). `uint8_array_view_inj_at` says the view of a plain byte array
  determines its bytes, and so every range inside it; its hypothesis has
  the shape PAL gives `_forall(size_t k, k < n ==> a[k] == _old(a[k]))`, so
  a callee that keeps a view's byte array keeps every other view's fields
  inside it.
- Per member `m`: `union_U_is_m u` (the view is defined), `union_U_get_m u`
  (the view), `union_U_active_m u` (a ghost bool equal to `is_m`), and
  `_focus_m` / `_unfocus_m` / `_switch_m` / `_rest_m` as for a tagged union.
  `_unfocus_m` writes some encoding of the struct back *over* the union's
  first `sizeof m` bytes, so the bytes past the member are kept. A member
  that is itself an overlay union is always `is`.
- The leaves a view reads are the fixed-width integers, which are readable
  when their bytes are plain; `bool`, whose byte must also be 0 or 1;
  `size_t`; and pointers, including function pointers, whose bytes must
  encode *some* pointer, provenance included (`ptr_view_ok`). Decoding a
  pointer is not computable, which is why views are ghost. An array field
  must have integer elements, or be of structs that have views themselves
  and no padding between elements (`array_view_ok` / `array_view_g`, a
  ghost sequence; both are opaque to SMT, so a store elsewhere keeps them by
  congruence on the unchanged bytes).
- Every union reachable from an overlay union is an overlay union too,
  `_overlay` or not. Its bytes are part of the same object, and every layer
  reads them through its own members, so a union nested in a layer's view
  -- an anonymous union of alternative names for a parameter area, say -- is
  punned just as the outer one is. A struct view sees such a field as its
  bytes, not as a member's view, and so needs nothing of them: an opaque
  `char` area another layer has stored pointers into still has a view.
  The exception is a named union the translation unit also uses as a whole
  value -- a parameter, a return value, a global or a local (including an
  array of them), like a status word that is passed around by value. An overlay union has no whole values,
  so such a union keeps its tagged model everywhere, and a field of it inside
  an overlay is an *island*: its type there is `union_U__island`, a member-less
  overlay union of the same size and alignment, i.e. the field's bytes, which
  the view does not look into. An island is loaded and stored whole, as a
  value of `U`'s tagged type, when `U`'s first member can be read whole
  (`union_U__island_load`/`_store` at an offset into bytes, and
  `union_U__island_read`/`_write` on an island object of its own, for a
  field reached through a pointer to its struct). A load needs
  `union_U__island_readable b` -- the bytes are a representation of a `U`
  whose first member is live, which a contract writes
  `s.Field.M0._active` -- and returns that value; a store writes some
  representation of the value (what the padding gets is not said) and no
  other byte, so the other views' fields keep theirs. The outer overlay
  union's `union_V_union_U__island_read`/`_write` do the same at a constant
  offset. A field of the island's first member, when that member is a struct
  (`p->status.lo`), is read by loading the island whole (so it needs
  `union_U__island_readable`) and projecting the field from the first member's
  value. Reading any other member of an island, a field below a nested union
  or array, a bit-field, or an island whose first member holds a union, is
  rejected; `_unchanged` of it works as for any region.
  Members of an overlay union may be structs, unions, scalars (with the same
  `is`/`get`/`focus` functions as a struct member) or integer arrays (whose
  elements are reached by the scalar accessors below, at constant
  subscripts; they have no functions of their own).
- Per scalar type `X` whose size divides the union's alignment:
  `union_U_X_read a o` needs the bytes at offset `o` to be plain and returns
  their decoding; `union_U_X_write a o x` makes the union
  `overlay u (X_bytes x) o`. That is the frame property: a store changes
  exactly `sizeof X` bytes. A field of another member keeps its value when
  its bytes are disjoint from those, and is clobbered when they overlap
  (`overlay_union_clobber_bad`).

In a function body, a member path `r->A.B[k].C` that ends at a scalar of one
of those types, through struct fields and constant indices, is translated as a
read or write of the *outermost* overlay union at the constant offset of the
path; the arms it passes through are never focused. Any other use of a member
(passing `&r->Params` to a callee, a non-constant index, a bit-field) focuses
the whole arm, and a store through it uses `_switch_m`. In contracts,
`r->A.B.C` means `union_U_get_A(...).B.C`, `_active(r->A)` means
`union_U_active_A`, and there is no tag guard: the read is well defined
exactly when its bytes are, which is what the body's read checks.

A struct that holds an overlay union has no whole-value writer either, so
`x = (T){ ... }` into one is taken apart (`split_overlay_init`): a store per
field -- the ones the literal leaves out get their C zero -- and, for the
overlay union's part, a store to the arm the literal initializes, recursively
while the part still holds an overlay and, inside the arm, down to its scalars,
since a whole member of an overlay union is not stored (`overlay_struct_literal`).
C leaves the bytes of the union outside the initialized member unspecified, so
the split is made only when that member -- an omitted union's first -- covers
every byte of the union without padding; otherwise the literal is refused
(`overlay_struct_literal_stale_bad`).
For a tagged union stored as an island, the store writes the tagged value
as a whole: a designator selects its member, and an omitted initializer
initializes its first member recursively. This also applies to nested
array elements. The store does not prescribe padding bytes. Inputs that
read the destination are evaluated before its fields are overwritten;
the destination itself must be repeatable (`overlay_island_init`).

`_unchanged(lv)` in a postcondition says the object `lv` names has the bytes
it had on entry. Inside an overlay union it is
`Overlay.range_unchanged u' u o (o + n)` for the outermost overlay union `u`
on the path, with `lv` at offset `o` and `sizeof(lv) == n`. Elsewhere it is
equality of values. It is how a layer that does not interpret a region --
the parameter area of a request, which the layer above has stored pointers
into -- promises to leave it alone: comparing the region element by element
with `_old` would need its bytes to be plain, and they are not. The lemmas
on `range_unchanged` give the same fact for every range inside the region,
including ranges reached through a slice of an enclosing object, which is
how the caller's fields in it are known to keep their values. The offset is
computed as in a body (an outer subscript of a multi-dimensional array steps
over whole rows); a path under an overlay union whose offset is not constant
-- through a bit-field or a variable subscript -- is rejected rather than
weakened to equality of values.

Being an overlay is contagious: every union nested in a layer's view of an
overlay union is punned (except a whole-value union, which becomes an island),
and which unions are punned is decided per translation unit: a union not
declared `_overlay` is punned in a unit that nests it in an overlay union, and
keeps its tagged model in a unit that does not, so the two units' Pulse
types for it differ. Every struct or
union that contains an overlay union, at any depth, is a sequence of bytes
too, and has no whole values.

What is rejected:

- A whole-member store (`r->Params = p`) and a whole-value read or write of
  an overlay union or of a struct with one in it (its value is bytes with
  provenance, which a program cannot hold). C11 6.2.6.1p7 leaves the bytes of other members unspecified after a
  member store, so the frame property cannot be claimed; write fields instead.
- Reading a field whose bytes were never written (`overlay_union_unread_bad`).
- A constant subscript past the end of its array, even when its bytes are
  inside the union (`overlay_union_oob_bad`), in a body or in `_unchanged`.
- `_unchanged` of a place under an overlay union at an offset that is not
  constant (`overlay_union_unchanged_reject`).

Tests: `overlay_union` (scalar stores through three views of a layered
request, each keeping the fields of the others that it does not overlap; a
constant subscript into a byte array; lending an arm to a callee, including
one whose contract promises a byte array back element by element, after which
the fields of other views stored in those bytes are still known; a
two-dimensional subscript, whose outer index steps over whole rows, also in
`_unchanged`);
`overlay_union_unread_bad`, `overlay_union_clobber_bad` (a store into `Params`
claimed not to change `Generic.Parameters[8]`, which it overlaps),
`overlay_union_whole_bad`, `overlay_union_2d_bad`, `overlay_union_oob_bad`;
`overlay_union_leaves` (pointer, function
pointer, `bool` and `size_t` leaves; a lower layer whose parameter area is
an anonymous union of byte arrays the upper layer stores pointers into, and
which promises it `_unchanged`; a nested union with a scalar member; an
island, a named union also returned by value, loaded and stored whole both
through a pointer to its struct and through the outer overlay; an array of
one-byte bit-field structs);
`overlay_union_unchanged_bad` (a store into a region promised `_unchanged`),
`overlay_union_unchanged_2d_bad` (the same, for a row of a two-dimensional
array), `overlay_union_unchanged_reject`.

#### Ownership through an overlay

An overlay union has no tag, so nothing in its bytes says which member's
pointers are live. `_owning` on one member says that member's are: a pointer
to the union then carries the deep ownership of that member's struct
(`_own`), at the member's view of the union's bytes.

```c
union _overlay req {
    _owning struct params params;   /* struct params { struct ctx *ctx; uint32_t seq; } */
    struct header header;           /* struct header { uint64_t opaque; uint32_t status, flags; } */
};
```

generates, beside the union's `_pts_to`:

- `union_req_own u p s = pure (union_req_own_ok u) ** struct_params_own (union_req_get_params u) p s`,
  where `_own_ok` says the bytes of each owned pointer read as a pointer;
- `_own_scatter`/`_own_gather`, between that and the member's `_own`;
- `_own_same u y`: equality of `u` and `y` on the byte ranges of the fields
  the member's ownership reads, and `_own_follow`, which moves the ownership
  from `u` to any `y` the union now holds with `_own_same u y`;
- per owned pointer at offset `o`, `_own_at_o_read`, a load of it that comes
  back as the term the ownership is at, so that what it points to is found.

A contract on a `union req *` states `union_req_own` next to
`union_req_pts_to`, as for a struct with an `_own`. In a body:

- A read through any member, and a load through `params.ctx`, open and close
  the ownership around the statement; ownership is unchanged.
- A store through any member to bytes the ownership does not read
  (`header.flags`, `header.status`, `params.seq`) is followed by
  `_own_follow`: the ownership is the same afterwards. A whole union value
  stored into another member (`header.ev = e`, an island) is bytes too, and
  so is followed the same way -- also when it is written through
  `(&r->base)->...`, as a macro handed `&r->base` does: the ownership is
  found on the enclosing union.
- A store of a struct-typed field of the owning member (`params.last = *v`)
  goes through a focus on that member, so its bytes are not a scalar's.
  It is followed by `_own_follow_view`, which needs the member live in the
  new value and each owned field read through it unchanged: the member's
  view says so of every field the store did not name.
- A store that touches those bytes (`header.opaque`, which is where `ctx`
  is) is not followed: the ownership stays keyed to the value before the
  store, and a later dereference of `params.ctx` finds nothing it may use
  (`overlay_union_own_clobber_bad`).
- Passing `&r->m` to a callee, for any member `m`, lends the member's bytes.
  The union's value before the call is named, and `_own_follow` is tried
  after it. It holds when the callee's contract says the bytes the
  ownership reads come back: `_ensures(_unchanged(b->header.opaque))` gives
  `Overlay.range_unchanged`, which `Overlay.range_unchanged_overlay` carries
  through the overlay of the callee's result onto the union. A callee that
  promises nothing loses the ownership (`overlay_union_own_lend_bad`).
  A `const` parameter needs no promise: a nested overlay union lent to one
  is focused with `_focus_read_m`/`_unfocus_read_m`, which give the union
  back as the very term it was, so the ownership is not touched.

At most one member may be `_owning`, and it has to be a struct whose `_own`
is not empty; otherwise the union is skipped with the reason. `_owning`
anywhere else (a struct field other than a `_nullable` pointer to one
object, or one to a struct that is not complete before it, as in a
recursive struct; a member of a union that is not `_overlay`) is reported
rather than ignored.
Tests: `overlay_union_own` (including `set_last`, `clear_ev_then_count`,
`clear_base_ev_then_count`, `call_then_count` and
the `const` lends `peek_flags`, `peek_then_count`, `peek_only`),
`overlay_union_own_clobber_bad`, `overlay_union_own_lend_bad`,
`overlay_union_owning_reject`.

A call can also be passed the address of a field of what an owned pointer
reaches, `f(&p->ctx->seq.v)`, whether `ctx` is a struct field or sits in the
`_owning` member. The place is opened the way a read of it is: the ownership
`ctx` is read out of is scattered, the pointee focused down to the field, and
both closed after the call, so the callee's postcondition about the field is
what the caller sees afterwards. Storage the callee is to fill (`_out`) is not
lent this way. Tests: `own_deep_lend` (through a struct and through a union),
`own_deep_lend_bad`.

Limitations:

- Floats are not leaves; a field of floating type has no view.
- An array of pointers or `bool`s has no view.
- A scalar store is assumed to change only its own bytes. C11 6.2.6.1p6 lets
  a store into a *struct member* make padding unspecified; that is ignored,
  as everywhere else in Palow.

### Known deviations

- **Over-aligned types are not modelled.** Ordinary alignment is (see
  "Alignment" above), but `_Alignas` and `aligned_alloc` are not: a type whose
  alignment exceeds `max_align` can be given no storage at all, since `malloc`
  promises only `max_align` and there is no other source. This is a
  restriction, not an unsoundness -- such a program is rejected, not accepted.
- `( +! )` is total, so forming an out-of-bounds pointer is not itself
  rejected; only out-of-bounds *access* is, because `mem_pts_to` is available
  only for in-bounds ranges. This is strictly more permissive than ISO C.
- `mem_pts_to_disjoint` requires one side to be exclusively owned rather than
  the general `~(p1 +. p2 <=. 1.0R)`. Writes need full permission anyway, and
  the restricted form is far easier for the prover to apply. Both ranges also
  have to be non-empty, which is not a weakening but a fact: two zero-length
  ranges at the same address are not disjoint, and a zero-length range carries
  no ownership to separate them with.
- Addresses are assumed to fit in a pointer word (`Ptr.addr_bound`, below
  `Target.addr_limit`), so that a stored pointer's address round-trips through
  `ptr_sizeof` bytes. This is a target property, the same one the scalar sizes
  already depend on.
  It cannot be derived from `SizeT.fits`, which is abstract.
- `uint8_t_pts_to` requires provenance-free bytes, so a pointer's
  representation bytes cannot be read one at a time as `unsigned char`. Real C
  (and PNVI) allows this and expects the copy to preserve provenance. `memcpy`
  covers the common case; a byte-at-a-time copy loop would need a `byte`-level
  read/write pair that keeps the provenance, which is easy to add but not yet
  there.
- `uintptr_to_ptr` takes the intended allocation as a ghost argument instead of
  choosing nondeterministically among the exposed allocations containing the
  address. This is PNVI-ae-udi's "user disambiguation" resolved statically, and
  it is a restriction only for programs that genuinely rely on the ambiguity.
- The effective-type index is defined and carried by layer 0 but not enforced:
  no typed load demands `read_ok` and no typed store produces `store_etypes`,
  so the index is a fact about the bytes that nothing yet has to respect.
  Until stage 3 lands we are strictly more permissive than ISO C, in the
  direction of accepting programs clang may miscompile.
- `size_t` is pointer-sized and `SizeT.v` is assumed to be below
  `Target.addr_limit` (with `SizeT.fits_u32` always, and `fits_u64` on 64-bit
  targets), for
  the same reason and with the same justification as `Ptr.addr_bound`.
- Palow has no *total* function pointers. Divergence is inferred per body,
  after the wrapper text is built, so every `__fp` wrapper is `divergent` and
  `_total` is not reflected in it. A caller therefore gets `stt_div` where the
  old model would have given `stt`, which is sound but loses the termination
  argument across an indirect call.
- A `_refine` on a `_nullable` parameter is stated as written rather than
  wrapped in `unless_null`. That is a *stronger* precondition than C's -- the
  caller must establish the refinement even when passing NULL -- so it is
  sound, but it is less useful than the old model's phrasing.
- `--palow` translates the user's `_requires`/`_ensures` clauses where it can,
  but all-or-nothing per function: if any clause is untranslatable the whole
  contract is dropped and a `(* contract dropped: ... *)` comment is emitted in
  its place. 107 of 480 contracts are currently dropped this way. A passing
  `make palow-check` therefore says that the translation typechecks, not that
  every function could be implemented against its real contract -- for a
  dropped contract the function has no obligations left to fail.
- `malloc` may return null here, and the old model's allocator cannot: PAL
  emits `Pulse.Lib.C.Ref.alloc_ref`, which always succeeds. So C that
  allocates and then dereferences or frees without testing the result
  translates today and is refused by `--palow`. This is the deviation being in
  the honest direction -- the refused programs have a real bug -- and where the
  function returns `void` the fix is the one a C programmer would make anyway:
  test the result and return early. Six admitted bodies came back that way, and
  the checks verify unchanged under the old model too, so nothing had to be
  hidden behind `#ifdef PALOW`. What is left is the case where there is nothing
  to return early *with*: a function whose job is to allocate and hand the
  block back -- `mk_point`, `alloc_int`, `mk_itemx`, `get_ops` -- cannot test
  the result without its return type becoming `_nullable`, and a `_nullable`
  *return* is an annotation neither model has. Five admitted bodies wait on
  that.
- An `if`'s two arms must agree on which locals and `_out` parameters hold a
  value and which still hold uninitialised storage; those are different
  slprops and there is nothing to join them to. For a single-object `_out`
  struct, the tracked slot is the pointee `*p`: writing `p->f` in both arms
  leaves the same scattered-field set, and writing every field in both arms
  leaves the same gathered value. This is a real restriction on the C we
  accept rather than an artefact. Pure and liveness-only `_ensures` on an
  `if` leave Pulse to infer the join; ownership-bearing annotations are
  emitted with the rest of the frame. A mixed direct-store/call join can lose
  an output-value equality when another cell is framed across the branches;
  this occurs even without reading the framed cell. An explicit ownership
  postcondition with a typed value binder and the pointer cell's ownership
  works around this inference limitation; `init_mixed_addressed` in
  `out_param` preserves the exact output value this way. Mentioning a data
  pointer's cell does not grant or require function-pointer validity.
  An explicit ownership join carries an untouched, unwritten scalar output
  as storage, without inventing a value. Nullable storage keeps its guard
  unless the current arm has opened it. `uninit_join_frame` covers a later
  write after both guarded and non-null joins; `out_param_live_uninit` still
  rejects claiming initialized pointee ownership after such a join.
- An `_out` pointee is uninitialised, but the pointer parameter itself is an
  initialised C object. Taking that parameter's address, including in a proof
  annotation inside a branch, allocates its local cell at function entry.
  Initialisation tracking identifies the incoming pointee; a use through the
  local cell first proves that its current pointer still names that object.
  This is a checked equality, not an assumption that reassignment did not
  happen. `out_param` and `out_struct_fields` cover addressed parameters,
  nested initialisation, and forwarding to another initializer.
  `out_param_rebind_store`, `out_param_rebind_call`, and
  `out_param_rebind_fields` reject writes through a rebound pointer that would
  leave the original output unwritten. `out_param_live_uninit` checks that an
  initialised pointer cell does not make its pointee initialised.
- A single-object `_plain` parameter may be passed to an `_out` callee when
  the caller supplies its own spatial contract. This does not grant storage
  or infer whether it is initialized: the callee must prove its native
  uninitialized points-to precondition for the actual C pointer value.
  `out_param` covers scalar and record storage, an addressed pointer, and
  rebinding to a separately owned output while preserving the original
  storage. `out_param_unowned` rejects forwarding without storage.
- A single-object `_nullable _out` parameter arrives with
  `unless_null p (T_pts_to_uninit p)` and normally returns an existentially
  quantified initialized value under the same guard. An ownership-bearing
  `_ensures` still replaces that automatic output ownership. A non-null
  branch must initialize the object; the null branch changes only its empty
  guard, using an arbitrary zero-valued ghost witness, not a C store or a
  claim about a null pointer's bytes. Repeated null checks use the initialized
  payload after a write or forwarding call. Completing a record's fields also
  completes the tracked `_out`, including before a later whole-object write.
  `nullable_out` covers scalar and record outputs, early returns, forwarding,
  addressed parameters, exact values, and null/non-null callers.
  A caller takes back what it handed an optional parameter (entry 48):
  a declined output's empty guard is discarded, and a supplied pointer whose
  ownership PAL emitted comes back out of the guard. Nullable output arrays
  remain unsupported, and a
  null-path witness requires a type whose ghost zero value can be constructed.
  `nullable_out_uninit`, `nullable_out_unchecked`, `nullable_out_rebind`, and
  `out_param_null` reject unwritten outputs, unchecked writes, rebinding, and
  null passed to a required output.
- A pure parameter refinement such as `_refine(*this == value)` on a
  nullable pointer is conditional on non-nullness, at each end where its
  pointee is initialized. In particular an optional output gains the
  refinement on return, not on entry. Only `this` gains access to the guarded
  value; other nullable pointees remain unavailable. Arithmetic definedness
  stays under the nullness and short-circuit guards. `nullable_refine` covers
  inputs, outputs, updates, forwarding, and null/non-null callers;
  `nullable_refine_bad_value`, `nullable_refine_undefined`, and
  `nullable_refine_other` reject wrong values, evaluated division by zero,
  and an unguarded read of another optional output. F* can still eagerly
  reduce a machine division at literal zero under a false guard; the
  null/zero caller keeps its zero divisor symbolic to avoid that verifier
  normalization limitation.
- The layer-1 points-to predicates are abstract (`CTypes.fsti`,
  `Scalar.fsti`). This is not a matter of taste: a transparent definition
  makes F\* unfold to `encode` when it has to equate two branch-joined values,
  and the proof fails. Byte-level reasoning goes through `t_reveal` and
  `t_conceal`.
- An array parameter's postcondition indexes the *final* sequence, so
  `_ensures(return == *p)` becomes `Seq.index val_p' 0` rather than an
  index into the initial one. That is the right reading for a function that
  may write through `p`, but it differs from PAL today, where `*p` in an
  `_ensures` is resolved against the pointer's current contents in a model
  that does not name the two states separately.
- A translated local always gets a stack slot, even when it is never assigned
  and its address is never taken. An F\* `let` would be cheaper, but choosing
  it needs an analysis whose failure mode is silent, so it is deferred until
  there are measurements to justify it.
- `Etype.ctype` is a closed enumeration covering the types the model uses,
  standing in for what PAL would generate per translation unit. Making it open
  would mean generating `access_ok` per type, which is the same code-generation
  step as every other per-type definition; nothing in the development relies on
  the enumeration being fixed.

## Milestones

1. **Done.** Layer 0: `ptr` with provenance, `bytes`, `mem_pts_to`, split/join/
   disjointness. No translator changes.
2. *In progress; specifications, contracts and straight-line bodies are
   translated.* The
   scalar typed layer is done for the full set of C scalar types (now including
   `size_t`), together with per-type stack alloc/free, `rewrites_to` on reads,
   and `memcpy`. `Pulse.Lib.C.Palow.Examples` fixes the target by hand.

   The translator has a `--palow` mode (`src/pass/emit_palow.rs`) that emits,
   for a whole translation unit, a single `PalowSpecs.fst`: one Pulse `fn` per
   C function, with `ptr` parameters instead of `ref t`, `t_pts_to` instead of
   `Pulse.Lib.Reference.pts_to`, and erased ghost binders for the pointed-to
   values. Bodies are translated for straight-line scalar code -- locals as
   `t_stack_alloc`/`t_stack_free` pairs, dereference as `t_read`, assignment as
   `t_write` -- and everything else gets an `admit()` naming the construct that
   stopped it. `make palow-check` runs this over every test and typechecks the
   result.

   Contracts are translated too. What makes this tractable is that `elab`
   already inserts the explicit `(_specint)` and `(_slprop)` casts that mark
   where a machine value becomes a mathematical one, so the emitter has only to
   follow them. The parameter modes become different ownership shapes rather
   than different types: `_out` starts from `t_pts_to_uninit`, `_const` uses
   `preserves` with a permission binder, `_consumes` appears in the
   precondition only, and a plain parameter gets an existential final value.

   Pointer *extent* is the one thing Palow does not make go away. Every C
   pointer has the same F\* type, which is what removes the pointer-kind
   inference from the translator's type assignment -- but a `T p[]` still owns
   a sequence rather than a single `T`, and that has to be said somewhere. It
   is said in the contract: array parameters get
   `array_pts_to t_repr esize p perm xs` with a `Seq.seq` ghost binder,
   `p._length` becomes `Seq.length xs`, and `*p` becomes `Seq.index xs 0`. The
   distinction moves from the type to the specification; it does not vanish.
   Because `Seq.index` is partial and a postcondition cannot appeal to the
   precondition for its own well-typedness, the emitter collects the bounds it
   needs and conjoins them into the same `pure`.

   Conditionals are translated, and the translator does not have to help.
   Pulse computes the join itself: every Palow points-to predicate carries
   `@@@mkey` on its pointer argument, so the two arms' slprops are matched by
   location and the differing value argument is joined into a `match` on the
   condition. No `ensures` annotation is emitted on an `if` at all, and the
   emitter tracks no values -- the same way `let mut` behaves in ordinary
   Pulse code.

   The join does not match pure facts, though: one about a value an arm
   computed survives only under that arm's condition. A parameter's
   `_refine` holds on every path, so where an arm hands the parameter to a
   call or writes it, each arm that reaches the join packs the refinement
   into the points-to with `refined_fold` -- `refined_pts` is keyed on the
   pointer like the rest -- and `refined_unfold` after the `if` gives it back
   about the joined value. An `ensures` on the `if` would say the same, but it
   would also have to restate everything else, and lose what it did not.

   Getting there required abstracting layer 1. As long as `t_pts_to` was a
   transparent `let`, F\* would unfold it past `mem_pts_to` down to the
   `encode` call and then try to prove two `encode` applications equal, which
   it cannot do for the `match` terms a join produces; with `t_pts_to` an
   abstract `val`, the goal is discharged by congruence on the value argument
   and goes through. `CTypes` and `Scalar` therefore have interfaces now, and
   sizes, alignments and the `t_repr` relations live in the `.fsti` while the
   predicates are opaque. Clients that used to `fold`/`unfold` a scalar
   predicate go through the `t_reveal`/`t_conceal` pair the modules already
   exported for exactly this purpose -- which is also what the design intended:
   the byte-level view is reachable, but only deliberately.

   The one thing the branches do have to agree on is which locals hold a value
   and which still hold uninitialised storage, since those are different
   slprops. That is a real restriction on the C we accept rather than an
   artefact: an `if` that initialises a local on one path only genuinely
   leaves two different states behind. `test/palow_if` is the test for all of this.

   Assertions are translated. `_assert(p)` becomes the loads that `p`
   mentions followed by a Pulse `assert (pure ...)`. This is where the
   deliberate absence of value tracking has to be paid for and turns out to
   cost nothing: a contract has a ghost binder for everything it owns and can
   name a pointee without touching memory, but a body has no such binders, so
   an assertion about `*p` loads `*p` first. A load is the identity on the
   state and its postcondition carries `rewrites_to`, so the proposition Pulse
   ends up checking is exactly the one the C source wrote. Pulse A-normalises
   a call inside `assert (pure ...)`, so most of those loads need no name at
   all, and leaving them in place is better than lifting them: the obligation
   then mentions the contract's own ghost binder rather than a generated
   temporary. An access that also has to open and close a focus does keep its
   name, because the load sits between the two. Both sides of a conjunction
   are loaded, since the loads have to precede the assertion rather than sit
   under it; C's short-circuiting is invisible because an assertion has no
   side effects. `test/palow_assert` covers locals, pointees, an
   assertion following a write, two pointees at once, an ordering through
   `_specint`, and an element of an array parameter. Mathematical division
   and remainder use the same operators as in contracts, including their
   nonzero-divisor proof obligation. The quotient/remainder and bounded-scale
   cases in `test/palow_assert` exercise them;
   `test/palow_assert_zero_divisor` rejects division without that proof.

   Loops are translated. This is the one construct where the translation has
   to ask the C source for something the old model never needed. Pulse infers
   the join for an `if`, but nothing invents a loop invariant, so the emitted
   `invariant` has to restate the *whole* ownership frame: one existential
   binder per live local and per parameter pointee, the points-to that binds
   it, and only then the proposition the C source wrote. A consequence is that
   `_live(x)` carries no information any more and is translated to `True` and
   dropped -- the restated frame already claims the storage, and the old
   model's habit of listing `_live(*p)` in an invariant to keep a pointee
   framed has no analogue here.

   Two syntactic facts about Pulse shaped the output. There is no boolean
   binder on an invariant: `invariant b. ...` parses as a projection and is a
   syntax error, and nothing has to relate the loop's condition to the frame,
   because Pulse re-runs the condition against the invariant and hands its
   truth to the body and its falsity to the exit. And no `decreases` is
   translated -- C has no termination annotation to translate -- so a function
   containing a loop is emitted `divergent`. The loop head keeps the same
   inlining treatment as an assertion, since Pulse A-normalises a call there
   too. `test/palow_loop` covers a loop over locals only, one writing through
   a pointer parameter, and one focusing and unfocusing an array element in
   its body while the invariant holds the whole sequence.

   The refusals in `Body::loop_` are each a real gap rather than caution: a
   loop carrying its own `_requires`/`_ensures`, a loop in a function with an
   `_out` parameter, one over a still-uninitialised slot, one whose condition
   needs a focused access, and one that first initialises a local in its body.
   The body is translated as if it were a branch, so it cannot introduce
   slots.

   A note on how this was validated, because it nearly was not. F\* comments
   *nest*, and quoted C is full of accidental delimiters: `_ensures(*x)` opens
   a nested comment and `(int *)` closes one. `Examples` had been unbalanced
   since it was written, so everything after line 41 -- `swap`, `sum_two`,
   `array_get`, `array_set` -- was a comment, and F\* reported "Verified
   module" for code it had never read. Fixing the comment exposed four real
   errors in the previously dead half. `opt/check-comments.py`, run from `make
   test`, now guards against this class of silent success.

   Allocation is translated, and it is where the payoff of layer 0 shows up
   most directly: `malloc` is an ordinary function with an ordinary
   specification, so the emitter has no `Malloc` case that pattern-matches on
   the AST to guess an allocated type. It emits `malloc t_sizeof`, and the only
   thing about the C type that reaches the model is its size. A custom
   `xmalloc` with the same postcondition would need no translator support at
   all.

   The price is that the specification is *honest about failure*, and that
   turns out to change what C is acceptable. The old model's `alloc_ref` cannot
   return null, so C that ignores the result of `malloc` verifies against it;
   Palow's `malloc` hands the block back under `unless_null`, so the source has
   to test the pointer before it can touch the storage. Three test bodies that
   verified under the old model are now refused with "whose allocation was not
   checked for null", and that is the right answer: those programs have a null
   dereference in them. The `unless_null` elimination has to be spelled out on
   both arms, since a bare `rewrite` cannot see through an `if` decided by a
   pure fact.

   After the check, a block is indistinguishable from a stack allocation --
   `t_claim_uninit` turns the bytes into the same write-only view a
   `t_stack_alloc` hands out -- except for the `freeable` beside it, which is
   what `free` spends. So the store, load and assertion machinery needed no
   changes at all; only the diagnostics did, since a dereference of an
   unchecked block is a different failure from a dereference the contract never
   granted. `calloc` differs only in the byte pattern its postcondition names;
   its zeroing is not yet carried into the claim, so a `calloc`ed block still
   arrives write-only.

   `test/palow_alloc` covers `==`, a bare truth test, `calloc`, reading a block
   back, and allocating a pointer-sized object. The remaining polarity --
   `if (p != NULL) { ... }`, where the *then* arm owns the block -- is
   translated but cannot be an acceptance test, because the old model still
   owns the block on the arm that C takes when the pointer is null and
   therefore leaks there; the emitted shape is in `Examples` instead.

   Globals are translated, and here Palow deliberately changes nothing. The
   design PAL already settled on is about *who owns a global*, and that
   question does not depend on how memory is modelled, so the same three pieces
   come across unchanged: an immutable global -- `const`, or `_pure` -- is
   published as an F\* constant and read with no ownership at all, its address
   is an assumed `ptr`, and the permission that would let something write
   through that address stays under an existential in an assumed `acquire`, so
   no client can ever gather a full one. A mutable global gets the address and
   nothing else; with no points-to ever produced for it, no permission can be
   derived, which is what makes handing the address out inert.

   Assuming the address rather than allocating it is what C says -- a global
   has one fixed address for the whole run -- and it is why `&g == &g` holds
   definitionally rather than needing a lemma. The one thing that had to be
   separated is the address from the value: every addressable global has an
   address, while reads are translated only where a value was published. Scalar
   constants, constant arrays, and now constant structs whose initialisers are
   closed all publish that value; anything outside the syntactic constant
   subset remains an abstract `assume val`. An access *through* a global's
   address is refused, because nothing here owns the storage behind it.

   This was the largest single unblocking so far -- 17 bodies -- mostly because
   a great many test functions mention a constant in passing.
   `test/palow_global` covers assertions over an immutable global, an immutable
   global read as a value, and the pointer identity of a mutable global's
   address.

   `switch` is translated, and it is the one statement where the shape of the
   Pulse output mattered more than the translation. Desugaring a `switch` into
   a chain of `if`s is correct and it verifies, but the cost is not tolerable:
   Pulse infers a join and a frame at every level of the chain, so a
   sixteen-case function nests sixteen deep and ran for over sixteen CPU
   minutes on its own. Emitting a flat Pulse `match` instead brings the whole
   file to twelve seconds. The price of the flat form is that Pulse infers the
   join of an `if` but not of a `match`, so the frame at the join has to be
   written out -- which is exactly the loop-invariant machinery, an `exists*`
   over every live slot with its points-to, plus a `pure` clause. That clause
   comes from the annotation PAL already requires on a `switch`, so no new
   source annotation was introduced; the invariant construction was simply
   factored out and shared between the two.

   Only a `switch` whose cases all end in `break` reaches this code at all --
   fallthrough and a `return` inside a case are desugared into locals and `if`s
   by an earlier pass, and those were already translated. A case listing
   several labels duplicates its body, since Pulse has no or-pattern.

   Functions are now written out in call-graph order rather than source order.
   C only requires a *declaration* before a call, while F\* requires the
   definition, and everything Palow emits lands in one module -- so a body that
   called a function defined further down the file used to be refused for a
   reason that had nothing to do with the memory model. The callee map is built
   from signatures alone, before any body is translated, and the bodies are
   then sorted by what they actually call. Recursion is the one case that
   cannot be sorted away: F\* would want `let rec` and a termination argument
   that C does not supply, so a call that closes a cycle is refused by name and
   the rest of the body is kept.

   `_let` declarations are translated too, and they are the clearest case of
   something the memory model has no opinion about: a `_let` is a name for a
   proposition or a mathematical value that several contracts share, with no
   code and no memory behind it, so the definition Palow emits is the one it
   would emit under any model. It becomes a `GTot` -- or a `Ghost` with the
   `requires`/`ensures` it carries -- and goes into the same table as the
   `_pure` functions, so a contract that mentions one is translated by exactly
   the same path.

   This needed `Spec::value` to learn the boolean connectives. A `_Bool`-valued
   `_let` is *used* as a proposition but has to be *defined* as an F\* `bool`,
   since something will go on to compare it with `true`; the two readings of
   `&&` had to be kept apart. Five bodies came back, all of them functions
   whose overflow obligation was stated with a shared range predicate.

   A batch of scalar gaps was closed at the same time, none of which had
   anything to do with the memory model and all of which were blocking whole
   test files: the shift operators, the conversions between `size_t` and the
   signed types, a pointer used as a truth value, and a negative constant at an
   unsigned type. The last is the only one with a decision in it -- C reduces
   the constant modulo the width, and F\* has no negative unsigned literal to
   write the result with, so the reduction is done in the translator. The
   shifts are gated on the contract having translated, for the same reason
   signed arithmetic is: their width obligation comes from the source's
   `_requires`.

   Two call-site restrictions came off. The first was a bug: a `_plain int32_t
   *` used as a truth value was not recognised as a pointer, because the
   conversion looked through typedefs but not through the annotation wrappers.
   The second was a guess that turned out to be wrong -- passing an array to a
   callee was refused on the theory that the sequence and its permission could
   not be handed over, and in fact Pulse frames the `array_pts_to` and infers
   the permission implicit without help. The refusals a call can still hit are
   now named individually rather than lumped together, which is how the
   remaining ones -- `_out`/`_consumes` parameters, and `_refine`d ones --
   became visible as separate problems.

   A struct local was the last kind of automatic storage with nothing behind
   it. The machine layer got `mem_stack_alloc`/`mem_stack_free`, which hand out
   and take back a flat range of bytes, and everything above that is
   *generated* rather than axiomatised: for each struct Palow emits a
   `stack_alloc` whose body carves the range into the fields with the same
   `mem_split` the scalar layer uses, a `stack_free` that puts it back with
   `mem_join`, a `forget` that drops the values, and a `write_uninit` that
   installs them. This is the payoff the aggregate experiment was for -- there
   is no new axiom for aggregates, only a proof per struct.

   Two things about the carve are worth writing down. It has to run *right to
   left*: `mem_split a n` leaves the prefix at `a` and the suffix at `a +! n`,
   so splitting at descending offsets keeps every suffix pointer literally
   `a +! <absolute offset>`, whereas splitting the other way round nests the
   arithmetic into `((a +! 4) +! 4) +! 1` and the solver does not see through
   it. And the first field is written as plain `a`, not `a +! 0sz`, because a
   `rewrite` will use `add_zero` but slprop matching will not.

   The other half of this was padding. `struct_S_pts_to` was the separating
   conjunction of its fields, which is what makes field access an `unfold`, but
   it left the gaps clang inserts owned by nobody -- so a struct that came out
   of automatic storage could never go back into it, having dropped the gap on
   the way through the points-to. Ownership of a struct now includes a
   `struct_S_padding` conjunct, one existentially quantified byte range per gap
   with only its length pinned, which is also the more faithful reading of C:
   the padding is part of the object. It costs nothing at a field access, since
   it sits in the hole predicate untouched, and it is what makes `forget` and
   `write_uninit` pass storage straight through.

   With storage available, a struct initialiser became worth translating, and
   it is an F\* record literal. A *partial* initialiser is still refused: C
   fills the fields the source leaves out with zero and the emitter has no zero
   to write for an arbitrary field type, so it says so rather than guessing.
   The nineteen "local `X` is struct S" admits are gone; five bodies came back
   immediately and the rest moved on to their next blocker, which is mostly
   that the struct is read or written a field at a time before it has been
   initialised as a whole -- the `init` flag is per slot, and a struct wants it
   per field.

   A field of a *nested* struct came next, which is the same problem wearing
   three different hats: an anonymous member, a first-field cast and an
   explicitly nested struct all arrive as a field access whose base is itself a
   field access. The focus machinery only knew how to reach a base that had an
   address, so it opened one level and stopped. It now recurses: reaching
   `o->in.v` focuses `in` out of `outer` and then `v` out of `in`, and closes
   both in the opposite order. The two orders have to be kept apart, because a
   write through the inner field changes the outer struct's value and a read
   does not, so the outer field closes with the general unfocus in one case and
   the read-only one in the other.

   An assignment used as an expression -- `a = b = v`, or `(y += x)` -- was
   refused only because nothing had written the arm. C says its value is the
   value stored after the conversion to the left operand's type, and
   elaboration has already inserted that conversion, so the emitted store and
   the emitted value are the same term.

   The array-local design went in as designed, and the pleasing part is how
   little of it is new. `maybe_repr` makes an element an `option t` -- `None`
   represents any bytes of the right width -- and `array_pts_to` at that
   representation *is* the predicate for a local array; `array_split`,
   `array_join`, `array_focus` and `array_unfocus` all apply to it unchanged,
   because none of them ever looked at the representation. Allocation is one
   generic proof and needs no unrolling per length: `mem_stack_alloc` gives
   `esize * n` bytes and `Seq.create n None` is what they represent. The two
   wrappers that tie the storage to the array live in a new module, because the
   machine layer sits downstream of the array layer and cannot be opened from
   it.

   A write to `a[i]` focuses the element, drops to the raw bytes, and comes
   back up through the element type's own `_write_uninit` -- the same path a
   scalar local takes -- so the emitter has no notion of an uninitialised
   element to track. A read needs `Some? (Seq.index xs i)`, which is C's rule
   about reading an uninitialised object, and it appears where it belongs: as
   an obligation on the generated code, not as a case the translator refuses.
   The sequence in the proof state is the initialisation state.

   The one asymmetry is that both directions close through `array_unfocus`
   rather than `array_unfocus_read`. What a read puts back is `Some` of what it
   found, which is the same element only up to a proof, and slprop matching is
   syntactic; going through the general unfocus leaves a `Seq.upd` that the
   solver collapses instead.

   A function pointer is a `ptr`. This was a two-line change -- `TypeT::FnPtr`
   joins `TypeT::Pointer` in the two type maps -- and it is the same decision,
   made again, that gave every data pointer a single type: a code address is an
   address, so it gets the address type, and the whole storage layer
   (`ptr_repr`, `ptr_pts_to`, `ptr_read`, `ptr_write`, `ptr_stack_alloc`)
   applies to it without a line of new model. That is the case for collapsing
   the type index in miniature. The existing translator has a `func_ptr a b`
   indexed by the argument and return types, and so would have needed a
   `funcptr_repr` per C function type, an axiom in the machine layer for each,
   and a story for what a cast between two of them means; here there is nothing
   to add, and a cast is the identity because there is only one type to cast
   between. What the *value* means -- which specification the code at that
   address satisfies -- stays where `Pulse.Lib.C.FuncPtr` already puts it, in a
   pure `valid f div pre post` relation that is not about memory at all, and
   that relation is the next piece to port. Thirty function-pointer locals and
   every struct with a function-pointer field stopped being skipped
   immediately, because storing and passing a callback never needed to know its
   spec; only calling through it does.

   A mutable global is owned by the caller. The ownership arrives as a
   `requires` conjunct and leaves as an `ensures` one, at whatever value the
   body left, which makes a global an ordinary slot that happens to have been
   allocated before the program started and is never released -- the storage
   layer needed one new field, an address, and nothing else. The part C does
   not say out loud is *which* globals a function's contract has to name, and
   the answer is not just the ones its body mentions: calling a function that
   touches a global means holding that global at the call, so the sets close
   under the call graph. That is a least fixed point over a finite set, which
   is why recursion is no obstacle.

   One rule fell out of running it. A global that nothing in the file can store
   through is immutable for the whole run whatever its declaration says, and
   handing its ownership around is strictly worse than publishing its value:
   the caller supplies an arbitrary value, so everything the initialiser said
   is lost, and contracts that used to hold stop holding. So a global is owned
   only if some body assigns to it or lets its address escape. The corpus is
   almost entirely of the other kind, which is the honest reason the body count
   barely moved: what this buys is a shape, not coverage. It also cannot be
   acceptance-tested here, because the existing translator refuses to write a
   mutable global at all -- which is rather the point.

   Decaying a named function to a pointer works, and the wrapper is what makes
   it work. `valid` relates an address to a *flat* specification -- `x:a ->
   y:erased c -> stt_div b (pre x y) (post x y)` -- so the arguments become one
   tuple and every binder becomes explicit, and `pre_of`/`post_of` read the
   pre and post back off that type. So the function's contract has to be
   written out a second time, in that shape, as a `func_g__fp` wrapper whose
   body is a single call to `func_g`; `&g` is then
   `of_fn_div (pre_of func_g__fp) (post_of func_g__fp) func_g__fp`, and because
   a function pointer is a `ptr` that value goes into a local, a field or an
   array with no further ceremony. A wrapper is emitted only for a function
   whose address is actually taken.

   Only a function whose parameters carry no ownership gets one so far. A
   pointer parameter's `exists*` is what the witness type `c` exists for, and
   naming the witness is the caller's job at an indirect call; until that is
   translated there is nothing to name it with, so `c` is `unit`. The effect on
   the counts is small and worth being precise about: the fifteen bodies that
   were refused for a function pointer now get as far as the `_ghost_stmt` that
   seeds validity, and are refused for inline Pulse instead. That is real
   progress -- the blocker moved -- but it is progress the histogram records as
   a transfer rather than a gain.

   An indirect call is the other half, and it turns out to be the half that
   makes the first one pay. Where a pointer's target is known -- it was stored
   into the local from a `&g` a moment ago, and the emitter tracks that -- the
   call is `call_div (pre_of func_g__fp) (post_of func_g__fp) addr <tuple>`,
   with `of_fn_div_valid` before it to produce `is_valid` and `drop_is_valid`
   after it to discard it. The address passed is the decay term itself rather
   than a load of the slot. That is the same value, and it keeps `is_valid` and
   the callee syntactically identical, which matters because slprop matching is
   syntactic; going through a load would leave a `pure (f == g)` that nothing
   can discharge.

   The point of doing this is that Palow now establishes for itself exactly the
   facts the existing translator has to be told by hand. In the corpus those
   facts are seeded by a `_ghost_stmt` mentioning `Pulse.Lib.C.FuncPtr`, and
   that ghost statement is inline Pulse, which was blocking the whole body. So
   Palow drops it. Dropping a ghost statement is always sound in the direction
   that matters: a ghost statement is a proof hint, so removing one can never
   make a proof succeed that should have failed, only the reverse. Palow drops
   precisely the hints about the old function-pointer model, because it emits
   the replacements itself, and still refuses every other ghost statement,
   which says something it has no other way to learn.

   **Superseded.** Sound is not the same as right. Recognising a statement by
   the library name at its head and discarding it throws away what the author
   wrote without saying so, and it pins the emitter to a list of names
   belonging to a model that is going to be removed. The list is gone. A ghost
   statement that means something only to the old model is now gated out of
   the C with `#ifndef PALOW`, which states in the source what was previously
   inferred in the emitter; `test/packet_space_connection` had already been
   doing this with a pair of `#ifdef PALOW` macros. What Palow still reads for
   itself it recognises *structurally*, as an antiquotation token rather than
   as a string: `$unfold-uninit`, `$fold`, `$scattered`, `$gathered`,
   `$activate`. Everything else is emitted as written, so a statement Palow
   cannot honour fails loudly instead of vanishing.

   The last string match was the one thing on that list Palow *reads* rather
   than emits: the witness of an indirect call, which is information only the
   author has, and which was spelled as a call to the old model's eager-intro
   rule `Pulse.Lib.C.FuncPtr.eta_expanded_erased`. It is now `$witness`, an
   antiquotation of its own, so no part of the emitter's behaviour depends on
   a library name any more. Like `$scattered` and `$gathered` it is
   Palow-only, and for the same reason: the two models need *different*
   witnesses at the same call -- Palow's is the tuple of ghost arguments
   alone, the old model's pairs it with a resource witness -- so the call site
   has to say which it means regardless. The old emitter refuses it with a
   diagnostic rather than mis-reading it.

   Together these are worth thirteen bodies -- the transfer described above,
   reversed and then some. It is not testable in-tree for the same reason the
   written global is not: a `test/palow_*` file has to verify under the
   existing translator too, and that translator needs the `_ghost_stmt` that
   Palow has just made unnecessary. The corpus is the evidence.

   Two smaller gaps fell out of reading the refusals afterwards, both of them
   ordinary work rather than design: an increment or decrement in statement
   position and `memset` were being refused by a catch-all whose message hid
   what it was actually refusing.

   An increment is a read, an add and a write, and the only thing worth saying
   about it is that the old value has to be bound to a name *before* the write,
   because after the write there is nowhere left to read it from. That is also
   exactly what makes `x++` and `++x` differ: both emit the same three steps,
   and they return the bound old value or the new expression respectively. Only
   an integer increment is translated; on a pointer it is pointer arithmetic
   and belongs with that cluster. Worth twelve bodies.

   It also turned up a missing assumption rather than a missing feature.
   `SZ.add` carries a `fits` precondition, `FStar.SizeT.fits` is abstract, and
   Palow had no way to discharge it -- the existing translator gets this from
   `Pulse.Lib.C.Assumptions`, which Palow does not open. Since `CTypes` already
   assumes an LP64 `size_t` twice over, for `size_t_bound` and for the
   conversions, the honest place for it is beside them: `size_t_fits`, with an
   `SMTPat`, so a `size_t` addition whose bound the source has established does
   not need a hint at every use.

   `memset` came next, and it splits cleanly in two. Zeroing a whole object
   raises the padding question this document has already asked once: a
   structure write sets the field bytes, but `memset` sets the padding too, so
   the two are not the same operation at the byte level. It turns out not to
   matter, and for a reason worth recording. Padding is already its own slprop,
   `struct_S_padding a p`, which says the bytes are owned and says nothing
   about their contents; both operations leave that untouched. So translating
   the `memset` as a write of the type's zero value forgets that the padding
   became zero, and forgetting is the safe direction -- the result is a weaker
   postcondition, not a wrong one.

   That needed a `struct_S_write` beside the existing `struct_S_write_uninit`,
   which is `struct_S_forget` followed by the uninitialised write. Composing
   the two rather than writing the fields in place is not a detour: both need
   the full permission anyway, and it keeps the padding handled in one place
   instead of two. The zero value itself is built structurally, and two types
   are deliberately absent from it. A pointer is absent because an all-zero
   pointer is the null pointer only on a target that says so, and the byte
   layer has no such assumption. A union is absent for a better reason: zeroing
   it is a statement about bytes, and which value that names depends on which
   member is read afterwards.

   The other half -- `memset(a, 0, n * sizeof(T))` over an array -- wants a
   fill in the array layer, which does not exist yet, and a structure with an
   array field is refused for the same reason. That is ordinary work and is
   left for next.

   Publishing an array global was worth more, and it is the same idea as the
   immutable scalar global one layer up. `_pure const char padded[16] =
   "packets";` cannot be written by anything, so it does not need to be an
   object at all: it is published as a sequence constant, and `padded[0]` is
   `Seq.index var_padded 0` -- a term, with no ownership, no focus and no
   sequencing, which is also what lets it appear inside an assertion. The
   initialiser arrives already padded out to the declared length, so the value
   is a `Seq.create` with one `Seq.upd` per element that is not zero.

   How the value is written down turned out to matter more than anything else
   here. The first attempt was a `Seq.create` with one `Seq.upd` per element,
   and it does not scale: checking that against a length refinement costs a
   subtyping step per element, and the corpus' thousand-element table took a
   test run from fifteen minutes to over half an hour without finishing. A flat
   list fixes it, exactly as `array_spec_of_list` does in the existing model.
   The value is one application, and the length comes out of `normalize_term`
   in an implicit rather than from the solver. `const_seq` is abstract, and
   that part is load-bearing: left transparent it is `Seq.seq_of_list`, which
   is recursive, and the solver unfolds it instead of using the indexing lemma
   -- which works for the first few elements and then quietly stops.

   Indexing is settled more directly still. A constant index into a constant
   table is just the element, so that is what is emitted: nothing can write the
   global, so the value is known at translation time, and the solver never has
   to walk the list at all. The thousand-element table now verifies in three
   and a half seconds. Reducing a symbolic index needs the list lemmas, and
   those work in isolation but are crowded out by the generated file's other
   patterns -- which does not bite yet, because a symbolic index needs a
   `_requires` to be in bounds and the one case in the corpus has none.

   Two limits, then, and neither is arbitrary. The length is in the type, so a
   constant subscript carries its own bound; a computed one still needs the
   function's `_requires`, and without one it is refused rather than emitted to
   fail. And `_pulse_opaque_to_smt` on the declaration is honoured, hiding the
   value from SMT while leaving the length visible.

   The same reasoning generalises past arrays. Any path into an immutable
   global -- a field, an element, a field of an element -- reads a value that
   nothing in the program can change, so it is settled at translation time and
   needs no ownership, no focus and no sequencing. Palow now walks such a path
   through the initialiser and emits the constant it arrives at, which is also
   what lets it appear inside an `_assert`. A path the initialiser does not
   mention is not a gap but the zero-fill C guarantees for the rest of a
   partial initialiser, so that is what is emitted. Only scalars fold; an
   aggregate path falls back to the ordinary read.

   A local pointer set once to the address of a place is the other case where
   nothing needs to be modelled. `int32_t *q = &p->first; *q = v;` -- which is
   what a first-field cast comes out as -- gives `q` no storage in C either,
   and modelling it as an object would mean holding a focus on `p->first` open
   from the declaration to the last use, with arbitrary statements in between.
   Substituting the place at each use avoids the question and is what the C
   means. It is only the same C if the place denotes the same object
   throughout, so the alias is taken only when nothing rebinds the pointer
   again and nothing rebinds any name the place is built from; writing
   *through* those names is fine, and is the point. A place that reads a
   pointer out of memory -- `q = &h->s->seq` -- needs one thing more: `q`
   holds the `seq` of the `h->s` of the moment it was set, and a store into
   `h->s` changes which `seq` the place names without touching `q`. So each
   such load is bound to a local when the alias is, and every statement that
   uses the alias first asserts the load still gives that value. A callee that
   leaves the pointer alone says so (`_ensures(h->s == _old(h->s))`) and the
   assertion is the solver's; a call on the right of a store through the alias
   is bound first, and any other call in a statement that uses it is refused.
   A pointer bound to a call whose contract says what it returns --
   `q = get(o)` with `get` declared `_ensures(return == &o->in)` -- is an alias
   of that place, with the call's arguments for the callee's parameters. The
   call is still made, its result is asserted to be the place's address, and
   any pointer the place loads is bound after the call. The arguments the
   place mentions have to be plain names, and `PATH` has to be reached through
   a pointer parameter. Handing the pointer itself
   to something else is still refused, because that hands out ownership of the
   place, which is the focus-across-statements problem again.

   A getter that may also return `NULL` -- `_ensures(return == NULL ||
   return == &o->in)` -- binds the same alias, but its result is kept in the
   pointer's slot, since `q == NULL` has to read the value `q` really has.
   The binding asserts that the result is `NULL` or the place's address, and
   every later statement that uses `q` for anything but a test against `NULL`
   (`q == NULL`, `q != NULL`, `!q`, `q` as a condition) is preceded by
   `_assert(q != NULL)`. That includes an `_assert` and a `_ghost_stmt`
   antiquotation, which read through `q` as the place just as code does:
   `_assert(q->a == 1)` must not hold of the place while `q` is `NULL`. So an
   access through `q` goes to the place only where `q` is known to be its
   address; whether it is not `NULL` is the caller's to prove, from a test or
   from the getter's contract. A use in `e` of `q != NULL && e` or
   `q == NULL || e` is not asserted, since it runs only where `q` is not
   `NULL`; a test inside any other larger condition, `q != NULL && a && b`
   included, is not looked through.

   Pointer arithmetic is where the low-level model is *simpler* than the one
   it replaces. `p + 3` is `p +! 3 * sizeof elem`, `p < q` compares addresses,
   and `p - q` is a byte difference divided by the element size -- exactly the
   identity C states, and nothing has to be tracked to say it. The old model
   carried a separate `_arrayptr` pointer kind whose comparison and difference
   needed a `base_of x == base_of z` precondition, because a pointer there was
   an array plus an offset and there was no other way to say two of them were
   comparable. Here they are addresses, so they always are. ISO C disagrees:
   `<`, `<=` and `-` are defined only within a single object (C11 6.5.6p9,
   6.5.8p5), and forming an out-of-bounds pointer is undefined even if it is
   never dereferenced. Palow is more permissive on both counts, which is the
   same deviation `( +! )` already had -- forming a pointer is not an access,
   and it is the access the ownership discipline governs.

   With arithmetic in place the ghost hints that went with it can go. Palow
   already dropped the hints about the old function-pointer model because it
   emits the replacements itself; the same is now true of the array-cell borrow
   discipline, the maybe-uninitialised discipline, and acquiring a global's
   storage. None of those exist here: an array access is a focus the emitter
   writes, initialisation state is `write_uninit` and `forget`, and a global's
   ownership arrives in the contract. Dropping a hint is sound in one direction
   only, and it is the safe one -- a hint can make a proof succeed that would
   otherwise fail, so removing one can only cause a failure. Every other ghost
   statement is still refused rather than silently discarded.

   `ptrdiff_t` gets no layer of its own: it *is* `int64_t` (or `int32_t` on a
   32-bit target), so it shares its storage.

   Reading a global through its address is the case that makes the alias pay
   for itself. `const uint32_t *p = &g; return *p;` is what most of the corpus
   writes, and it was the single largest remaining refusal once pointer
   arithmetic landed. The alias turns `*p` back into `g`, which is a published
   constant, so nothing is owned and nothing is read. Allowing a bare variable
   as the aliased place needed one correction elsewhere: taking a name's
   address normally counts as a write, since something may store through it,
   but an address that goes to an alias does not escape. Each accepted alias
   therefore pays back the write its own `&` charged -- and, since an alias
   that is *rejected* did let the address escape after all, that discount has
   to be withdrawn and the rest reconsidered, which is why the analysis is a
   fixpoint rather than one pass. The effect on the model is direct: globals
   that looked mutable only because their address was taken are immutable
   again, and go back to being constants.

   A global with no initialiser is not a gap either. A tentative definition is
   initialised as if by zero (C17 6.9.2p2), so its value is as settled as an
   explicit one. That zero is *not* the `memset` zero: C11 6.7.9p10 says an
   arithmetic member starts at zero and a pointer member starts at a null
   pointer, which is a statement about values rather than about bytes, so
   unlike the `memset` case it has an answer for a pointer and that answer is
   `null` on every target.

   Struct-valued constants use the same static-initialisation rule field by
   field. A `static const struct` with a brace initialiser is published as the
   generated record literal when every named field is itself a closed constant:
   integer and boolean literals, null pointers, global addresses, function
   designators (as the Palow `of_fn_div` value of the generated `Funcptr_*`
   wrapper), nested structs and fixed arrays. Fields the initializer omits are
   filled with the C static zero for their type, so omitted callback fields are
   `null`, omitted integer fields are typed zeroes, and omitted nested structs
   are recursively zeroed. If any field falls outside that subset, the global
   keeps the old abstract value instead of rejecting the program.

   `extern const T g;` stays refused. It is immutable, but which value it is
   was decided in another translation unit, and Palow emits one module per unit
   with nowhere to put the shared constant. The old model links them with a
   generated per-global module; doing the same here is a known gap.

   A `_refine` on a parameter is a conjunct of that parameter's points-to, so
   the place to put it is wherever that points-to is stated: on entry, where
   the caller supplies the ownership, and on exit, where the callee hands it
   back. Which of the two apply is decided by the parameter mode and not by the
   refinement -- an `_out` parameter has no incoming value, so only the exit
   side fires; a `_consumes` parameter is never handed back, so only the entry
   side does. The pointee map that already drives contract translation records
   exactly that distinction, one term per side with `None` where there is no
   value, so the rule reads straight off it.

   A refinement inherited from the pointee's declaration binds `this` to that
   value, not to the pointer. The clause can contain both propositions and
   ownership: its conjuncts go through the same refinement translator used for
   `_refine_value`, rather than treating an slprop as a proposition and emitting
   `pure (pure (...))`. `struct_pointee_refine` exercises pure and mixed clauses,
   separately owned pointer fields, mutation, and `_out` construction. Its two
   negative companions reject an invalid output value and a lost owned cell.

   Translating the clause needs no substitution. `this` is bound in the pointee
   map to the same pair of terms as the parameter it refines, and `*this` then
   resolves through the map like any other dereference. What it does need is a
   type: the clause is never elaborated, because `this` is free in it and
   nothing could have typed it, so `this` is also bound in a copy of the
   environment to the parameter's own type -- which is not a workaround but the
   definition of what `this` is.

   Until now the refinement was simply dropped and every *caller* refused, on
   the grounds that a caller which could not see the refinement would be
   proving against a specification weaker than the source's. That reasoning was
   right, and it is why the refusal now keys off whether the contract
   translated rather than off the presence of a `_refine` at all. Two kinds
   stay untranslated: `_refine_uninit`, which talks about a points-to that has
   no value here, and `_refine_value`, which binds a name the contract
   machinery does not carry. Neither drops the function -- the contract is
   marked dropped, which is what already stops a caller from trusting it.

   Which function an indirect call reaches is the one thing about a pointer
   that no points-to can say. `is_valid` relates an *address* to what the code
   there does, and the bytes of a code pointer say only where the code is, so
   an indirect call translates exactly when the emitter can name the target.
   It could previously do that only for a local slot it had watched being set.
   Three more ways of knowing were missing, and each is the same observation
   from a different angle.

   The first is that a copy carries the target with it: `fp2 = fp1` makes
   `fp2` reach whatever `fp1` reached. The rule that was there did not
   propagate, and -- more importantly -- did not *clear*, so a slot reassigned
   from something unknown kept its old note. Resolving the right-hand side
   with the same function that resolves a call site fixes both at once, and
   the clearing half is the one that matters, because keeping a stale note is
   the only way this could go wrong.

   The second is that the address is often not in a slot at all but written
   down in something immutable, which is the interesting case: a dispatch
   table is a constant, and the point of a constant one is that nothing ever
   stores into it. That is a constant path into an immutable global, which
   Palow already reads for any other type, so a call through `g_ops.op`
   resolves the same way `g_ops.n` does. A union member is included, but only
   the one the initialiser named: the bytes of the others are there, and what
   they mean at another type is a reinterpretation the initialiser did not
   decide.

   The third is that a wrapper has to exist for what those initialisers name.
   The decay analysis scanned function bodies only, so a table whose entries
   are mentioned nowhere else got a call to a wrapper that was never emitted.

   Two contract gaps were holding wrappers back for an unrelated reason, since
   a wrapper reflects the contract and so is refused when the contract is. A
   negation is a subtraction from zero, so it is undefined on overflow for the
   same reason and reads mathematically for the same reason; and an integer
   conversion in a contract is the conversion the body would emit, there being
   no reason for a contract to describe a narrowing differently from the code
   it constrains.

   What is left in this cluster is genuinely harder and splits cleanly. A
   callback parameter carries its target's contract in a `_refine`, which now
   reaches the emitted specification -- but the ones in the corpus are written
   as inline Pulse against the old model's module names, so they move with the
   inline-Pulse work rather than before it. A field of a *local* struct needs
   the note to be kept per path rather than per slot. And a function with a
   pointer parameter still has no wrapper at all: the witness type `c` in
   `valid` is `unit`, and threading a real one needs the caller to name the
   witness at the call.

   Three small things then finished the constant-global story, and all three
   are cases where the general rule was already right and only its reach was
   short. Reading a global *through its address* -- `const struct point *p =
   &g; return p->y;` -- is how C code normally gets at one, and the constant
   path did not follow the alias, so it saw a dereference of a pointer instead
   of a field of `g`. What an initialiser did not reach was being filled with
   the `memset` zero rather than the static one, which has no answer for a
   pointer: C11 6.7.9p10 says the member is a *null pointer*, and saying so is
   what lets `if (g.callback == 0)` translate. And an array the initialiser
   never reached is zero at every index, so the subscript need not be a
   constant -- the only case where a symbolic index reads as a value, and the
   common one, since a static aggregate with no initialiser is exactly that.

   An `_out` argument supplies storage without reading its pointee; the
   pointer itself is still evaluated. What the callee asks for is the
   write-only points-to. A local that has not been written and the caller's
   own `_out` parameter are already tracked, because the emitter needs them
   to choose between an initialising and an ordinary store. The call site
   records that this storage is now initialised. A `_plain` parameter can
   instead supply storage through an explicit spatial contract; the callee's
   precondition checks that ownership without inventing initialization state.

   The interesting case is passing storage that *has* been written, which C
   allows: `_out` says the callee writes the object, not that nobody wrote it
   before. There the value has to be given up first, which is the same step a
   local takes on its way to `_stack_free` and is a loss of knowledge rather
   than of ownership. `_consumes` at a call site is still refused, because
   ownership that does not come back is not something the caller's slot
   bookkeeping can currently spend.

   Everything above went into a single `PalowSpecs.fst` per translation unit,
   which was the right shape while the question was only whether the model
   typechecks. It is the wrong shape for a translator. A helper a user writes
   by hand has to be able to sit *between* two generated declarations --
   naming the first and being named by the second -- and a single module
   leaves nowhere for it to go; that is exactly why every `_include_pulse` is
   still untranslated, and it is the same reason an `extern` global cannot be
   linked to the translation unit that defines it. So Palow now emits one
   module per declaration, named as the old translator names them:
   `Struct_s`, `Global_g`, `Let_l`, `Func_f`.

   The split needed no reordering. The single-module output typechecked, and
   F\* requires a definition to precede its use within a module, so the order
   the chunks were already produced in *is* a valid definition order. All that
   is left to decide is which earlier modules each one opens, and that is read
   off the generated text: a chunk's top-level names are the identifiers at
   column zero after the modifier keywords, and a chunk opens every earlier
   module one of whose names it mentions. The edges only ever point backwards,
   so the graph cannot have a cycle -- which is not a detail, because F\*
   modules may not be mutually recursive while C declarations routinely refer
   to each other in an order the file does not fix.

   Reading dependencies out of generated text would be unforgivable for a
   general F\* input and is safe here for one reason: the text is generated.
   Every definition starts at column zero and every continuation line is
   indented, which the emitter maintains regardless because Pulse is
   indentation-sensitive. A false edge would only cost a redundant `open`; a
   missed one fails loudly at F\*.

   The output directory now also carries `TranslationErrors.fst` and
   `diagnostics.json`, so an IDE pointed at it finds what it finds for the old
   translator. `source_range_info.json` does not exist yet, because Palow
   emits strings rather than `pretty` documents and so has no source ranges to
   report.

   This also corrects a measurement. Before the split, `issue51_test` took
   1.2s under Palow against 1m30 under the old translator, which looked like a
   thirtyfold win and was mostly an artefact: the old side paid F\* startup 139
   times and Palow paid it once. One module per declaration now costs Palow 35
   seconds for the same 60 functions. The remaining 2.5x is real, but it is a
   quarter of what the single-file number suggested, and anyone quoting the
   old figure should stop.

   **Unions are the first generated type with a byte-level representation.**
   A generated struct still has none: its points-to is the conjunction of its
   fields', which says nothing about the padding between them, and that is
   enough for most uses. A union has no such conjunction to write, because its
   members overlap by definition, so `union_X_pts_to` has to go through
   `mem_pts_to` and a `union_X_repr` over the bytes. That is more work, and it
   pays for itself: having a byte-level representation is exactly the
   condition for being an array element or a member of another union, so a
   union can already be both where a generated struct cannot.

   `union_X_repr` is deliberately not injective. The bytes that encode one
   member also encode whatever the other members would read them as -- that
   *is* type punning, which is the reason C programs use unions -- so there is
   nothing to be injective about. Palow never relies on injectivity anywhere.

   The asymmetry between `union_X_focus_m` and `union_X_switch_m` carries the
   C rule. Focus needs to know that `m` is the member the value is tagged
   with, and hands out that member's value. Switch cannot know it -- the union
   may hold anything -- so it hands out uninitialised *storage*, and needs
   full permission for the same reason a write does. Reading a member is
   therefore translatable exactly when a write to that member came first,
   which is C's rule stated as a proof obligation rather than as prose. A
   write needs no such history and is never refused.

   The emitter tracks which member is live per address, and gives that
   knowledge up the moment control leaves: at a call, at either arm of an
   `if`, at a `switch`, around a loop, and at a whole-union write. Over-
   clearing costs an `admit()`; under-clearing would emit a read F\* rejects,
   so the bias is the safe one.

   Two smaller decisions. Every member gets a `union_X_rest_m` predicate for
   the bytes past it, including a full-width member whose rest has length
   zero: `mem_split` returns a suffix either way, a resource cannot be
   dropped, and telling the two cases apart is longer than not doing so. And a
   whole-union write matches on the *value*, not on memory, because nothing
   reads a tag that C does not store.

   **A struct gets a byte-level representation too, up to a size.** The
   earlier claim that a generated struct cannot have one was too strong: it
   was the *definition* of ownership that was field-wise, not the object. A
   struct now carries both views. `struct_X_pts_to` stays the conjunction of
   its fields' points-to, which is what a field access needs and what lets two
   fields hold different fractional permissions; `struct_X_repr` relates a
   value to the object's bytes, which is what an array element or a union
   member has to be. Neither is defined from the other. They are related by a
   generated proof, `struct_X_reveal` and `struct_X_conceal`.

   That proof is a partition argument run in both directions, and the
   directions are not symmetric. `_reveal` reveals each field's bytes and
   joins the pieces left to right; `_conceal` splits the object right to left
   and conceals each piece back into its field. Both orders are forced: joining
   right to left, or splitting left to right, nests the address arithmetic into
   `((a +! 4) +! 4) +! 1`, and the solver does not see through that. Going the
   other way every intermediate address stays `a +! <absolute offset>`. The
   automatic-storage carve had already discovered the splitting half of this;
   the joining half is its mirror.

   The representation pins the fields and says nothing about the padding, which
   is what C guarantees: the gaps hold unspecified values and two objects with
   equal fields may differ there. Ownership of the gaps is still part of the
   struct -- it always was, in `struct_X_padding` -- because an object that
   lost them on the way through `_pts_to` could never go back into storage.

   There is a size limit, and it is about the proof rather than the model.
   `_reveal` has to recognise each field's slice of the finished object
   through the appends stacked above it. A separate pure `_bytes_slices`
   lemma first associates the suffixes, then exposes each field with at most
   two slice lemmas. This replaces a quadratic number of Pulse steps with a
   linear number of pure lemma calls, without repeatedly threading the
   entire ownership context through them. Very wide configuration records
   still enlarge the whole-object proof context, so those keep just the
   field-wise view. The cutoff is thirty-two fields.
   `_reveal` establishes each field's numeric byte length before
   joining the ranges, so the join queries need not repeatedly recover those
   lengths through nested representations. `wide_struct_bytes` checks a
   thirty-two-field record with inter-field and trailing padding as both a
   union arm and an array element.

   Four things fell out of having it. A struct can be an array element, so
   `struct point pts[]` is a contract rather than a skip. A struct can be a
   union member, which is what `test/dpe`'s `_u_context_t` needed. A struct can
   be claimed from raw storage without that storage having come from a stack
   allocation, because `_claim_uninit` is now separate from `_stack_alloc`. And
   a struct can be read as a whole value, which a by-value parameter needs.
   A union has no general `_read`: choosing an arbitrary active member would
   mean branching on a ghost tag inside a real function. A whole-union read
   can instead use a statically selected
   member. The generated `union_X_m_read` requires proof that `m` is active,
   focuses its bytes, reads its concrete value, and reconstructs that
   constructor while preserving the entire union's ownership and padding.
   No ghost tag becomes runtime data. The emitter selects a member from a
   preceding write or an unconditional `_active` contract, otherwise trying
   the first member with the same checked precondition. A local holding a
   previously stored runtime union value can instead forward that value,
   after proving that its byte ownership still holds. Calls, potentially
   aliasing writes, ghost statements, and loops invalidate these remembered
   values; a branch join retains only incoming names left unchanged on every
   path. This does not provide a general union decoder: a memory read with
   neither a retained value nor a proved active member still fails, as
   `union_value_unknown` checks.

   A struct containing unions now has a guarded reader when the first member
   of each nested union has a reader. Its precondition carries all those arm
   choices, including through nested structs and every element of an array
   field. A union-member reader carries its payload's nested requirements
   too. The body reads concrete fields and reconstructs the value, rather
   than inspecting an erased tag. `union_struct_arms` checks aggregate copies,
   field updates across calls, nested union members and arrays of aggregates;
   `union_struct_read_bad` rejects a copy that knows only the outer tag.
   Field accesses can establish their tag from a prior aggregate write as
   well as from a contract, with both cases checked by the same rewrite.
   Ghost statements still use the ownership witness rather than forcing a
   runtime reader's arm choice, including after switching to another arm.
   Probing an uninitialized union arm must roll back any ownership opened
   while computing its address; otherwise a nested array element is focused
   repeatedly. Fully supplied array initializers also need no default zero
   value for padding that does not exist.

   Two smaller fixes came with it. A common-initial-sequence union that PAL
   collapses into a struct was losing its layout: the table is keyed by how a
   type is spelled, and nothing moved the entry from the union key to the
   struct key, so every struct containing one was skipped for having a field
   of unknown size. And a struct carrying a `_refine` passed *by value* now
   reports a dropped contract instead of producing a body that cannot be
   proved -- the refinement is not part of the generated `_pts_to` yet, which
   costs nothing behind a pointer and is the whole contract for a value.

   **Brace initialisers.** Once a struct is a record and a union is a tagged
   value, `struct point p = { .x = 1, .y = 2 }` needs no writes at all: it is
   an F\* record literal, and `union foo f = { .x = 67 }` is `Union_foo_x 67l`.
   The earlier emitter refused a *partial* initialiser rather than guess at the
   missing fields, which was the right caution but not necessary: C says the
   fields you leave out are initialized as static objects, and `zero_initializer`
   builds their values: scalar zeros, null pointers, recursively initialized
   records and the first named member of a union. The union's constructor is
   fixed by C's initialization rule, not guessed from zeroed bytes.
   An omitted fixed-size array field now becomes a flat
   `Seq.create` of the element's zero value, including multidimensional arrays
   in C's row-major order. Explicit scalar fields keep their given values.
   `palow_array_init` checks zero and partial record initialisers and a matrix
   field. `union_struct_arms` checks omitted union fields, a partially supplied
   array of union-containing records, and local and static values with an
   implicitly initialized union whose first member is another union.
   This does not broaden the representations
   admitted for byte-zeroing with `memset` or `calloc`.

   A union initialiser also carries the one piece of information a union write
   has to record. The member it names is the member it makes live, and the
   emitter can read that off the source expression instead of trying to recover
   it from a value it has just erased -- so initialising a union and then
   reading the member back now works, which is the shape most union code in the
   test suite starts with.

   **Hand-written Pulse is spliced in as written.** `_ghost_stmt`,
   `_inline_pulse` and `_include_pulse` are escape hatches: the text is the
   author's, so the only thing to translate is the antiquotations, which are
   exactly the places where a fragment has to name something only the emitter
   knows. `$(e)` becomes whatever the C value `e` reads as, `$&(e)` its
   address, `$type` and `$field` the generated names. An `_include_pulse` block
   becomes a module of its own, ahead of everything that may name it, with its
   `open`s computed the same way as any other module's.

   `$unfold` and its relatives are the exception, and are refused rather than
   guessed at: they name helpers the old emitter generated around its own
   representation of a struct, and Palow's representation is a different thing,
   so there is nothing honest to point them at.

   This is where the two models stop being interchangeable at the source level.
   A fragment names the predicates of whichever model it was written for, and
   Palow's are not the old model's -- `int32_t_pts_to a 1.0R x` where the old
   model writes `a |-> x`. The decision was to let Palow's vocabulary be the
   default and to port the fragments; a test whose annotations then no longer
   make sense to the old translator carries a `palow-only` marker and is
   compiled but not translated by it. Eleven tests whose fragments are
   substantial proofs against the old model -- `container_of`, `core_ref`,
   arrayptr and nullable idioms, `dpe`, `func_pointer` -- carry the opposite
   marker, `palow-old-annotations`, and Palow drops their fragments for now.
   That marker is a backlog rather than a design: it names exactly the
   annotations still to be ported, and the count is meant to go to zero.

   **`_nullable` says the ownership is conditional.** A nullable pointer may be
   null, so what the contract owns is not the pointee but `unless_null p (...)`
   -- the ownership, unless there is nothing to own. Until now Palow dropped it
   entirely and emitted `requires emp`, and did so *silently*, which is worse
   than the gap itself: the whole measurement rests on every weakening being
   counted, and this one was not. It is now the guarded points-to, in all four
   parameter modes, with the erased value binder kept -- when the pointer is
   null the binder is simply arbitrary, which is exactly how the guard gets
   introduced.

   What the guard does *not* do is put the pointee back in scope. A contract
   that mentions `*p`, or a body that reads it, is talking about something the
   caller has not unconditionally granted, so a nullable parameter stays out of
   the pointee map and those cases report a dropped contract rather than
   quietly proving against a precondition nobody supplied. Inherited pointee
   refinements use a separate map of guarded values and are stated inside
   `unless_null`, on the same entry and exit sides as the points-to. This does
   not enable an ordinary unguarded dereference. The null-caller regression in
   `struct_pointee_refine` checks that neither the record nor its refinement
   demands ownership when the pointer is null.

   Fixing this exposed a second thing worth recording. The exit ownership was
   being built by appending the existential binder to a points-to with its last
   argument left off, which works only while the value is the last thing in the
   term. Inside `unless_null` it is not, and the emitted postcondition came out
   with the binder outside the guard. The binder is now substituted where it
   belongs, which is what it should always have been.

   Inline Pulse in a *contract* was the largest single cluster of dropped
   clauses -- 35 of the 91 -- and it is now spliced in as written, on the same
   terms as a ghost statement. A clause whose type is `_slprop` is ownership,
   not a proposition, so it goes into `requires`/`ensures` directly rather than
   under `pure`; the rest keep their `pure` wrapper. Both kinds are subject to
   the usual rule that a clause which cannot be translated takes the whole
   contract down with it, so a partially-understood specification is never
   proved. `_assert` of a hand-written slprop follows the same split, and its
   antiquotations are folded into the term rather than lifted into preceding
   statements -- a fragment is a single term, and a call spliced out of one
   would run.

   Two smaller things fell out of this. A fragment written across several lines
   was being dropped into a `requires` at column zero, which Pulse reads as the
   end of the clause, so a fragment is now flattened to one line (and one
   carrying a line comment is refused rather than mangled). And ghost
   statements following a `return` are no longer discarded: the returned value
   is bound to a name, `$(return)` resolves to it, and the statements run
   before the frame is released. That is the only way to establish a
   postcondition that talks about the result, and it is what `return_ghost`
   exists to test -- that test now verifies with no admits at all.

   The honest accounting is that the *dropped-contract* count went up, from 91
   to 99, because ten more tests were marked `palow-old-annotations`. Their
   fragments name things the old model has and this one does not -- `core_to_ref`,
   `arrayptr_pts_to`, the generated `__aux_raw_unfolded` helpers, `|->`, even
   the old emitter's mangled `return_1`. Before contract splicing existed those
   clauses were dropped anyway and the marker was unnecessary; now that
   splicing works, refusing them explicitly is what keeps the number meaning
   what it says.

   A second silent weakening turned up while doing this, with the same shape as
   the `_nullable` one: a `_plain` parameter carrying a `_refine_value` was
   skipped by an early-out that ran before the refinement check, so a
   user-supplied ownership predicate vanished without a note. The check now
   runs first. Both holes were found by reading the code rather than by any
   test failing, which suggests the remaining early-outs in the parameter loop
   deserve the same audit.

   Auditing the rest of the parameter loop for the same pattern turned up one
   more, though this one no test exercises yet. `_live(x)` was translating to
   `True` unconditionally, on the reasoning that the frame has already claimed
   the storage -- true for an owned parameter and for a local a loop invariant
   binds, and the reason `_live` clauses are dropped from invariants rather
   than conjoined. It is not true for a `_nullable` parameter, whose storage is
   exactly what the guard withholds: there, `_live(p)` *is* the claim that the
   guard is discharged, and answering `True` would grant it for free. Those
   parameters are now tracked separately and `_live` on one reports instead.
   The first attempt at this was stricter -- report unless the name is in the
   pointee map or the invariant's local bindings -- and it cost eight bodies,
   because a by-value scalar parameter is in neither map and is trivially live
   all the same. Being exactly as strict as the model requires, and no
   stricter, is the whole discipline in miniature.

   One structural prerequisite for underpinning `emit` turned out to be nearly
   free. The two emitters already write the same layout -- one flat output
   directory, one file per module, plus `TranslationErrors.fst` and
   `diagnostics.json` -- but Palow wrote no `source_range_info.json`, which is
   what an IDE uses to get from a generated file back to the code that made it.
   The old emitter builds that from a token-level range map its pretty-printer
   maintains; Palow has no such map and building one would mean rewriting every
   `format!` in the emitter. It does not need one. One module per declaration
   means the declaration's own range is the answer for the whole file, so each
   chunk now carries the source file, range and C name of the declaration it
   came from, and the document is emitted with an empty `mappings` list. That
   is navigation at declaration granularity rather than at token granularity,
   and an empty list is the honest way to say so: a wrong position inside a
   module would be worse than none.

   Splitting the marker was the next thing, because the count it feeds was
   quietly dishonest. `palow-old-annotations` is a backlog and is meant to
   reach zero. But four of the twenty tests carrying it exist *to* exercise
   what the old model has and this one deliberately does not: `antiquot` is a
   test of the `$fold`/`$unfold` antiquotations, which name generated struct
   helpers Palow has no counterpart for, and `core_ref_use`, `core_ref_struct`
   and `packet_space_connection` are tests of `_core_ref`, a concept this model
   removes outright. Those now carry `palow-model-specific` instead, and the
   note in the generated file says which kind it is, so a census separates
   them: **21 admits from the backlog and 6 from the floor**. Counting the two
   together would have made a permanent floor look like unfinished work.

   The split immediately paid for itself by exposing something neither bucket
   covered. `_allocated` is not a user annotation at all -- it is PAL's own
   macro, and it expands to a refinement whose predicate is an `_slprop`:
   `_refine((_slprop) _inline_pulse(freeable $(this)))`. A refinement that is
   ownership rather than a fact about a value had nowhere to go, so it fell
   through to the proposition translator and took five contracts down with it.
   Such refinements now go where the points-to goes, at whichever ends of the
   contract the parameter's ownership is stated.

   The fragment itself needed one more decision. This model's `freeable`
   carries the size of the block, because the right to free something is
   meaningless without saying how much, and a nullary macro has nowhere to put
   a `sizeof`. Rather than change `pal.h` -- shared with the old emitter, whose
   `freeable` takes one argument -- Palow recognises the shape `_allocated`
   expands to and rebuilds the term with the pointee's size, which is exactly
   what `_allocated` on a `T *` typedef means. Any *other* `_slprop` refinement
   is hand-written and is spliced as written. `sum_point` now verifies with
   `freeable var_p 8sz` in both directions.

   Quantifiers in contracts came next, and were the largest cluster left that
   needed no model work at all: `_forall` and `_exists` were simply absent from
   the proposition translator, which cost eight contracts across
   `compare_elements`, `implies`, `rec_fn`, `recursive_functions`,
   `reverse_test` and `with_pure_quantifier` -- every specification that says
   something about a whole array rather than about one element. The bound
   variable is bound at its C type, not at `nat`: `_forall(size_t i, ...)` is a
   claim about every `size_t`, and binding it that way is what lets every other
   translation path -- `a[i]`, `i < len` -- work unchanged underneath.

   The one real decision was where the partiality side conditions go. `Seq.index`
   is total only in range, and this emitter already collects the bounds
   obligations an indexing contract raises and conjoins them to the clause. A
   bound raised *inside* a quantifier must stay inside it: hoisting it out would
   be ill-typed, since the fact that makes the access total is usually the
   quantifier's own antecedent. So a quantified body is translated in a nested
   scope with its own obligation list, and the result is `forall x. G ==> p`
   (or `exists x. G /\ p`). That is weaker than `forall x. p`, and deliberately
   so: for an out-of-range `i`, `a[i]` is undefined in C, so "whenever the
   access is defined" is the faithful reading rather than a concession.

   Quantifiers inside an `_assert` needed a second, narrower answer. An
   assertion in a body translates by *emitting* the loads its operands need,
   and a load underneath a binder would have to run once per witness -- there
   is no such thing. A quantified assertion is therefore translated only when
   its body turns out to need no memory at all, and rather than predict that,
   the emitter translates the body and then checks whether anything was
   emitted, discarding it if so. That covers the pure quantifiers
   `with_pure_quantifier` exists to test and reports honestly on the rest.

   Naming a constant in a contract came next: `_forall` had made array
   contracts translatable, and the names a contract most often wants after an
   array are the ones C already treats as constants. Three shapes were dropped
   whole. An enumerator has no storage at all, so its value is the only thing
   there is to say about it and it is now inlined where it appears. A `const`
   this file initialises is already published by its own module as an F\*
   `let`, so a contract can simply name it.

   The third shape needed a decision rather than a lookup. `extern const T g;`
   is immutable, but which value it is was decided in another translation unit,
   and this emitter used to refuse it -- the reasoning being that there was
   nowhere to put a constant shared between units. One module per declaration
   has since made that false: `Global_g` is exactly that place, so an `extern`
   `const` is now published as `assume val var_g : T`, abstract but fixed. A
   reader learns that every read yields *the same* value, which is the whole
   content of `const` at an unknown initialiser, and that is enough for
   `_ensures(return == g)`. Reading one needs no ownership, for the same reason
   reading a known constant does not: nothing in the program can write it, so
   there is no moment at which the read happens.

   Making a contract name a global also exposed a gap in how modules are
   opened. A module's `open`s were derived from what its *body* uses, which is
   silently wrong whenever the body is admitted and the contract is not -- and
   that is now a common case rather than a corner. Contracts collect their own
   uses and both sets are unioned.

   The same work showed that the coverage harness had been reading the suite
   one file at a time, while the per-test Makefile hands PAL every file at
   once. A file is not a translation unit to PAL: it combines them, and
   `extern_globals` depends on exactly that, stating a contract about a `const`
   whose value is written down in a sibling file. Read apart, the two halves
   can only say that the value is fixed, not which one it is. The harness now
   translates each test in one invocation, which is both the honest scope and a
   slightly smaller one, since a function declared in a shared header used to
   be counted once per file that saw it.

   The last thing a contract can name that this emitter had no answer for was a
   word the *author* coined. Three annotations exist for that -- `_type` names
   an F\* type, a `_let` returning `_slprop` names a piece of ownership, and
   `_ghost_arg` adds a value that exists only so the contract can talk about it
   -- and none of them is the memory model's business. A `_type` never
   describes storage; an slprop-valued `_let` is hand-written Pulse by
   construction, since the model has no other way to spell one; a `_ghost_arg`
   has no representation at all, which is precisely what an erased implicit is.
   So all three are passed through, and `ghost_arg`'s `tank_owns(t, n)` now
   reads in `requires` and `ensures` exactly as it does in the old translator's
   output. A call to an slprop-valued `_let` is routed to the ownership side of
   the contract by the same split `_allocated` uses: the author gave a piece of
   ownership a word, and a contract that uses the word means the ownership.

   An allocation of an *array* is now translated. The model needs nothing new
   for it: `malloc` and `calloc` take a byte count, so `T *a = malloc(n *
   sizeof(T))` is a sized allocation followed by a claim that the range is an
   array of `T`, and after the claim the state is exactly what a fixed local
   array already leaves behind. A loop's invariant holds such a block, with its
   contents bound afresh, whenever the loop may change it: left out, it would be
   framed at the contents it had on entry, which no iteration that stores into it
   gives back (`test/heap_loop_fill`). The only genuinely new obligation is `calloc`'s
   promise that the storage arrives readable: that needs an all-zero range to
   *be* the encoding of the value zero, which is now a lemma (`encode_zero`)
   and is named explicitly at the claim, since the fact is wanted at `encode 4
   None (I32.v 0l)` and an `SMTPat` keyed on a literal `0` would not fire
   there. Overflow in `n * sizeof(T)` is the translator's problem, not the
   model's: a literal count is folded at translation time, and a variable count
   emits a `size_t` multiplication and is reported unless a translated
   `_requires` is there to discharge it.

   This gained almost no bodies on the existing suite, and the reason is worth
   recording: not one existing test checks the result of an array allocation
   against null. They all land instead on the pre-existing, honest refusal to
   dereference storage whose allocation was never checked -- so the cluster
   "an allocation is not translated yet" fell from ten to five, but five of
   those simply moved one wall further along. `test/array_alloc` exists to
   exercise the feature properly, with four functions that do check: a `malloc`
   written then read, a `calloc` read *before* it is written, a `calloc`
   written over its zeros, and `_length` of a heap array. All four verify with
   no admits.

   A sixth silent weakening turned up, and this one had been there from the
   beginning: a `_refine` on a parameter that is not a pointer was dropped
   without a word. Refinements were collected only while walking a parameter's
   *pointee*, so a parameter with no pointee -- a scalar, a function pointer --
   never reached the collection at all. Every callback parameter in
   `func_pointer` was in that position: its `_refine` supplies the `is_valid`
   fact the indirect call needs, and the emitted contract simply did not have
   it. Nine contracts across the suite were weaker than they looked.

   The fix has two halves. A refinement now says which of the two things it is
   by where `this` can be bound. For a pointer, `this` inherits the pointee
   entry and `$(this)` reads through it, as before. For anything else there is
   no storage, so `this` is bound as a local standing for the value, at the
   *peeled* type -- leaving the refinement on would make the binder's type the
   very thing being refined, and every question about what kind of integer
   `this` is would stop at the refinement and find no answer. And an ownership
   refinement that is not `_allocated` -- the only one PAL writes itself and
   the only one the model reads natively -- is now spliced under exactly the
   rule an `_inline_pulse` contract clause follows, and refused with exactly
   the same words when that rule says no.

   The net effect on the counts is a regression, and an honest one: dropped
   contracts went from 75 to 84 and six more bodies became untranslatable,
   because a contract that was never really there stopped pretending. All nine
   land in the `palow-old-annotations` backlog, since they are written against
   `Pulse.Lib.C.FuncPtr` and the old emitter's module names. `refine_fnptr`
   joined that backlog for the same reason. `test/refine_scalar_param` covers
   the half that is now genuinely supported: three functions whose refinements
   are load bearing -- without them no body can be shown not to overflow -- all
   verifying with no admits.

   With refinements on a value parameter working, a callback parameter follows
   directly, and this is the first place Palow says something the old
   translator has to be told. A function pointer's *value* -- which
   specification the code at that address meets -- is not carried by its bytes,
   so no points-to can grant it; it is the pure fact `is_valid f div pre post`,
   and the only way a body can call through a pointer whose target it does not
   know is for the contract to have handed one over. So a `_refine` granting
   `is_valid` on a function-pointer parameter is now taken at its word -- what
   else could it be granting? -- and licenses exactly that call. The pre and
   post are left to slprop matching rather than named: the fact in context is
   the author's, written in the author's words, and naming them here would mean
   reading those words.

   Such a refinement is stated at *both* ends of the contract, unlike a pure
   one. A pure refinement on a value parameter need not be restated on the way
   out, since the caller can derive it; but a resource is not a fact, and a
   body handed one and never asked to give it back would be left holding
   something it has no way to put down -- and a body that calls through the
   pointer twice needs it for the second call as much as the first.

   The other half is decay. Taking a function's address now *also* establishes
   what the code there does, as a ghost step beside the decay itself: it costs
   nothing, it cannot be wrong, and it means a concrete function can be passed
   straight to a callback parameter with none of the `_ghost_stmt` the old
   translator needs. What it does need is bookkeeping, because `is_valid` is
   `pure` behind a definition and Pulse will not absorb it unaided: a validity
   seeded while evaluating a call's arguments is put down after that call, and
   anything still held is put down when the function returns.

   One consequence had to be chased. `call_div` is in the divergent effect, so
   a body that calls through a pointer is divergent, and so is *its* caller --
   which is not known until that callee's body has been translated. The
   translation pass therefore repeats until the divergent set settles, in the
   same loop that already repeats until the call graph is acyclic.
   `test/fnptr_callback` covers the round trip: two callbacks, one taking a
   tuple and one not, each called both abstractly and with a concrete function
   passed in, all verifying with no admits.

   A smaller thing fell out of the same area. `const uint32_t *p = &g;` makes
   `p` an *alias* -- a name for the place `g` rather than an object of its own
   -- and using an alias as a value was refused outright, because handing out
   the value means handing out the focus that reaches the place, and a focus
   cannot outlive the statement that opened it. A global is the exception, and
   it is the exception for the same reason its address can appear in another
   global's initialiser: the address is a constant of type `ptr`, fixed for the
   whole run, so there is no focus to hand out and nothing escapes. Reading
   such an alias is now just the address. Seven of the eight admits in that
   cluster were globals; the one that remains genuinely is a local's.

   `break` and `continue` came next, and they turned out to be a question
   about a promise rather than about control flow: Pulse has both statements
   and they mean what C means. What Pulse also does, silently, is carry out of
   a `while` the fact that its condition is now false -- which is exactly the
   thing a `break` makes untrue, since it leaves from the middle, while the
   condition still holds. Pulse's own way of withdrawing that promise is an
   `ensures` clause on the loop, and a loop containing a `break` now carries
   `ensures true`. Nothing the source promised is lost by that: C makes no
   claim about a loop it jumped out of.

   What the author *does* claim at the exit arrives as `_ensures` on the loop,
   and here the two models part company. The old translator can put it
   straight into Pulse's `ensures`, because its locals are Pulse references
   and a specification may read one. Palow's locals are addresses, and every
   value a loop invariant talks about is bound existentially inside the
   invariant, so at the `ensures` there is no name for it. The claim is
   asserted just after the loop instead -- what holds at the exit is what
   holds immediately after it -- which costs the reads it names and means
   exactly what the source says. A `break` or `continue` that would jump past
   a local allocated inside the loop body is still refused, because neither
   statement runs the releases between it and the end of the body.

   Early `return` was the next thing, and it was already half done: a Pulse
   block is an expression, so leaving a function early means *being* the tail
   of what encloses you, and the translation already folded the statements
   after a returning `if` into the arm that falls through. What it did not do
   was believe its own construction. It asked whether a block leaves the
   function by looking at its last statement, which is wrong twice over: a
   `return` followed by the ghost statements that establish the
   postcondition is still a `return`, and an `if` both of whose arms leave is
   a block that leaves. And having built an `if` that is a value, it handed
   back no value for it, so a chain of early returns -- `if (d == NORTH)
   return SOUTH; if (d == SOUTH) return NORTH; ...` -- reported one arm
   producing a value and the other not.

   Both are now fixed, and the value is appended to the block rather than
   handed back, which is what makes a returning `if` a value in its own
   right. A `switch` in which every case returns follows for free. What is
   still refused is a `return` out of a loop, which needs a different shape
   than this one -- a flag, a `break`, and a test after -- and the message
   says so rather than blaming the `if`.

   A bug came out with it, of the kind only the second user of a mechanism
   finds. The validity of a function pointer, once seeded, is tracked so it
   can be put down again; but the tracking was not saved and restored across
   the arms of an `if`, so a validity seeded in the first arm was still
   believed to be held in the second, and the second arm tried to put down a
   fact about a function it had never mentioned.

   Nor was it put down where the scope that seeded it ends: a loop body or an
   arm left the fact behind, which neither the invariant nor the other arm
   has (#711). `end_seeds` now drops it at the end of the body, at a `break`
   or `continue`, and at the end of an arm. That loses nothing, since a call
   seeds its own. It stays only if an ownership clause at that point, or the
   function's contract, may ask for it (`fnptr_scope`, `fnptr_scope_bad`).

   `goto` came next, and it turned out to be the same construction again.
   PAL's frontend has already recovered the structure -- a `goto` out of a
   block reaches the statements after that block, and the block knows its own
   label -- so what is left is that Pulse has no jump. It does not need one.
   The statements after a labelled block are recorded as that label's
   continuation, and a `goto` is translated by translating the continuation
   *there*, on the path that jumped. Falling off the end of a labelled block
   reaches the label exactly as a `goto` does, so the block is translated with
   a jump appended and the two cases become one. The `if` fold that carries
   early returns needed only to be told that a `goto` also leaves a block.

   A nested conditional may leave on only one of its paths. It still needs
   continuation lowering at the enclosing `if`: looking only for an arm that
   always leaves misses the nested jump. The emitter distinguishes "may
   leave" from "always leaves", attaching the continuation to every arm
   that can fall through. `test/multiple_goto` checks both nested jumps and
   nested returns, including the value left by the fall-through path.

   The continuation is duplicated once per path that reaches the label, which
   is the price of not having a jump; the C this pattern comes from --
   `goto fail` and the unwinding ladder of `out_unlock: ... out_free: ... out:`
   -- has few enough of them that the generated code stays readable, and
   `test/multiple_goto`'s three-deep ladder verifies with no admits. Each path
   is typed on its own, which is why a label's `_ensures` -- the join
   condition the old translator needs to bring the paths back together -- has
   nothing to do here beyond being checked, and `_live` clauses have not even
   that, since the slots carry the storage already.

   A forward jump from a loop uses the same continuation, ending it with
   Pulse's explicit `return` rather than a tail value: executing the cleanup
   must leave the function, not resume the loop. The other arm of a
   conditional keeps its own storage state when the jumping arm returns.
   `test/multiple_goto` covers conditional and direct loop exits, a result
   initialized only on the jumping path, and void cleanup that writes an
   output before returning.

   An explicit ownership join can also carry a scalar or whole aggregate local
   that has not been written yet. Its frame uses `_pts_to_uninit`, not a
   made-up value, provided the clause does not read that local. Arrays,
   and partially scattered objects still need their own invariants.
   `test/uninit_join_frame` covers scalar and union
   storage initialized after a join; `test/uninit_join_frame_bad` rejects an
   initialized-value claim before the write.

   When only one arm writes a whole local, `_forget` on that arm gives both
   paths the same storage-only view. It does not change the bytes or
   initialize the other path. The local must be written again before it can
   be read after the join. This does not merge differing output-parameter,
   global, array, or partially scattered ownership states.

   A loop can likewise carry a whole unwritten local as storage when its
   invariant does not read the value, including when an ownership clause
   explicitly supplies its storage predicate. Such a clause replaces the
   generated predicate, not the scratch cleanup. Each iteration may write and
   read it; `_forget` restores the storage-only view at the backedge, `break`, and
   `continue`, without changing C's bytes. Nested loops keep separate storage
   frames. The loop does not establish that the local is initialized on exit:
   it may have run zero times. `test/palow_loop` checks implicit and explicit
   scalar scratch, union scratch across both jumps, and nested loops;
   `test/loop_storage_bad` rejects a read through the storage-only post-loop resource.

   Fixed-size array fields get their length from their type, including when
   the surrounding precondition is handwritten Pulse. A whole-field zero fill
   can also finish a partially initialized struct: it opens the field's
   optional-element storage, fills it, and uses the existing field-completion
   tracking before gathering the parent. `test/memset` checks the field's
   contents and untouched neighbors; `test/memset_field_overflow` rejects an
   oversized fill.

   `memset` was next, and it is the construct the byte-level model was
   supposed to make easy, so it is worth saying how easy it turned out to be.
   Zeroing an array needed one new axiom -- the machine layer can make a byte
   range all-zero, beside `memcpy`, which is the other place C admits that
   objects are sequences of bytes -- and one wrapper joining it to what the
   array layer already knew. That the elements then hold 0 is `encode_zero`,
   the lemma `calloc` already needed, and that every element's slice of an
   all-zero range is itself all-zero is `elem_bytes_zeroed`, which `calloc`
   also already needed. Nothing about `memset` is array-specific beyond those
   two, and nothing is per-element-type: the wrapper is generic in the
   element's representation relation, as everything about arrays in this model
   is.

   Only a fill of zero is covered, which is the fill C code reliably means --
   `memset` with any other value is well defined only for byte-sized types --
   and the fill is refused rather than guessed when the array's length is the
   caller's rather than settled here and the function has no translated
   `_requires` to settle it.

   Finding it cost more than writing it. A call to the new wrapper failed with
   "Application of a stateful computation cannot have a ghost effect", which
   says nothing about the cause: an implicit argument of a *non-ghost* Pulse
   function has to be one Pulse can erase, and the sequence the array holds
   was not marked `erased`. This is the second time that diagnostic has meant
   something other than what it says.

   The largest gap left in aggregates was storage for a structure with an
   array field. `struct guid { uint8_t bytes[16]; }` is the ordinary way C
   spells a fixed inline buffer, and until now such a structure had no
   automatic storage at all: every field shape but this one had a write-only
   view and an array had none,
   so declaring one as a local was refused outright. The missing view is
   `array_pts_to_uninit`, which hides the element sequence and keeps only the
   address and the length -- the length being the one thing the storage does
   determine, since `N` is part of the field's type. With that, four of the
   five generated storage operations stay what they were: claiming, revealing
   and forgetting an array field are folds, exactly as they are for a scalar.

   The fifth is not. Going from storage to holding a value genuinely writes
   bytes, and there are `N` of them to write, so filling an array field is the
   first piece of generated Pulse in this model that is a real computation
   rather than a rearrangement of what is already held. It is emitted once per
   *shape* -- element type, element size, length -- beside the structure that
   needs it, because the per-element write is per-type and there is no way to
   pass it as an argument.

   It is written as a recursion on the index rather than as a `while` loop,
   and that choice is the interesting one. A `while` in Pulse is divergent,
   and a divergent fill would make every function that declares such a
   structure divergent too -- a property of the memory model leaking into the
   specification of ordinary C code that merely has a buffer in it. A
   recursion with `decreases (N - k)` terminates, so nothing leaks. Reading a
   whole such structure is the mirror image, a second recursion accumulating
   the elements it has already read, ending in `Seq.lemma_eq_intro`.

   Two smaller things fell out. A brace initialiser for an array field is now
   a value: `{ 7, 9 }` for `uint8_t[16]` is a sixteen-element sequence with
   the tail zeroed, which needs the *target type* to say sixteen and so is
   read at the type rather than by `rvalue` alone. And a record literal names
   its labels without naming its type, so `{ fld_lo = 1 }` for a `struct pair`
   nested inside a `struct pairs` mentioned nothing that the scan deciding
   which modules to open could see. Modules now open what the modules they
   open need, which is the honest statement that F\* `open` is not transitive
   and these generated modules are one namespace.

   A local array with an initialiser followed, and it is the same shape of
   problem one level down. `char buf[] = "lo"` reaches the IR as a declaration
   and an assignment of a brace list that clang has already padded out to the
   declared length -- and an array is not assignable in C, so the assignment
   can only mean one store per element. Saying exactly that is the whole
   translation: each store goes through the element focus a subscript
   assignment already used, and the sequence the slot holds records what has
   been written, so `_assert(buf[0] == 'o')` afterwards is discharged by the
   same obligation any other read of a local array is.

   Passing that array to a function was the other half, and it is where the
   two views of an array meet. A local is held in the `option` view because
   its elements are written one at a time; a callee taking `T *` asks for the
   plain one, because it may read any of them. The conversion between them is
   two ghost steps with no bytes moving -- and the precondition of the first
   is precisely C's rule that reading an uninitialised object is undefined,
   which is to say that a local array may only be handed over once every
   element has been written. That is a proof obligation on the generated code,
   discharged from the sequence, and not a translator refusal. The way back is
   owed until the end of the statement, because it cannot be emitted until the
   call has been.

   Two addresses were being asked for that need not have been. `*(&x)` is `x`
   -- clang leaves the pair in the tree and nothing is loaded by it, so the
   address of a dereference of a reference is just the address underneath.
   And `&x` for a *named* object is a fixed address whatever happens to be
   stored in `x`: an assignment to `x` writes the object the alias already
   stands for, it does not change which object that is. Only a place computed
   *through* a name has to ask whether an intervening assignment moved it.
   Both were refusals where nothing was in doubt.

   A callback that takes a pointer was the next thing, and it is where the
   backlog of hand-written Pulse started to move. A `__fp` wrapper is the flat
   form `of_fn_div` can reflect -- `x:a -> y:erased c -> stt_div b (pre x y)
   (post x y)` -- and flat means no implicit binders, which is exactly what a
   pointer parameter has: the value the callee owns at it. So every wrapper
   was refused for anything but a function of values, and since a C callback
   is nearly always a function of a pointer, almost nothing could be decayed.

   The witness type `c` was put there for this and had never been used. Every
   implicit the specification has -- the value behind a pointer, the
   permission of a `const` parameter, a `_ghost_arg` -- is now a component of
   `c`, and the wrapper opens the tuple back up with a `let` inside its own
   contract, so the text of the contract is the text that was already being
   emitted. The caller of `call_div` then has to name the witness, and that is
   not an imposition: it is precisely the information an indirect call cannot
   infer from the pointer, namely which object the callee is about to be
   handed. In practice slprop matching sees it in the ownership being handed
   over, so the emitted call passes `_` and lets the match decide -- except
   when the witness is `unit`, where there is nothing to match and the one
   inhabitant is passed instead. Which of the two it is, is read off the
   function-pointer *type*: a parameter with a pointee contributes a witness
   component, one without contributes nothing.

   That needed a way for a test to say which model it is being translated
   for. Hand-written Pulse in a test names predicates, and the two models do
   not have the same ones; until now such a test simply carried a marker
   saying "not yet" and its fragments were dropped. `--palow` now defines
   `PALOW` for the preprocessor, so one source can carry both spellings under
   an `#ifdef` and be honest in both. `swap_struct` and `refine_fnptr` are the
   first two out of that backlog, and `refine_fnptr` in particular now
   translates with nothing admitted at all: the refinement granting
   `is_valid`, the wrapper carrying the callee's ownership, and the indirect
   call through it are all ordinary translated code.

   `_container_of` came next, and it is the clearest thing the flat pointer
   has bought so far. Recovering an enclosing structure from a pointer to one
   of its fields -- Linux's `container_of`, MsQuic's
   `CXPLAT_CONTAINING_RECORD` -- was, in the old model, a generated projection
   per field with two round-trip lemmas each, because a `ref` to a field and a
   `ref` to the structure were different kinds of thing and nothing related
   them but those lemmas. Here both are addresses, so the recovery is a
   subtraction and the projection back down is the matching addition, and the
   round trip is an equation about arithmetic rather than a generated axiom.

   The subtraction has to be total, and that is the one thing worth stating
   carefully. The offset fits only because the field pointer really does point
   into such a structure, and nothing in the pointer says so: `p` alone does
   not know it is `&s->f` rather than an arbitrary address. So `( -? )` is
   total in exactly the way `( +! )` already is -- forming a pointer is never
   an error here, only accessing through one -- and agrees with the refined
   `( -! )` wherever that is defined. What it is below zero is left
   unspecified, which is enough: a caller who knows the pointer came from a
   structure knows it as `base +! offset`, and `(a +! n) -? n == a` is then
   the whole round trip. Offset zero is the identity, which is what makes a
   first-member recovery NULL-preserving -- an intrusive list whose link sits
   at offset 0 is walked by recovering the node from the link, and the NULL
   terminator has to survive that or the walk never ends.

   `&s.f` became an address at the same time, and for a related reason: taking
   an address reads nothing, so it needs no ownership and no focus that would
   have to stay open past the statement. It is the structure's address plus
   the field's offset and that is all it ever was; the old refusal was an
   artefact of reaching for the machinery that *accesses* a field.

   `containing_record` is ported to this spelling and now states its contract
   rather than dropping it. What remains admitted there is honest and is the
   next cluster: a local that holds a pointer whose ownership the contract
   granted in the author's own Pulse is opaque to the emitter, which cannot
   see that the text covers the address the local holds.

   A pointer that is a fixed function of the parameters denotes one object
   for the whole call, and so a dereference of it is a parameter's dereference
   in every sense that matters. `addr` already lets a bare parameter's
   dereference through without asking who owns the target -- that is the
   contract's business and the frame matcher's to find -- and the same is now
   true of `_container_of(node, struct outer, node)` and of casts of such an
   expression. A pointer *loaded out of memory* is deliberately not admitted
   to this club: what it addresses depends on what was last stored there.
   `struct outer *parent = _container_of(node, struct outer, node);` is C's
   ordinary spelling of the recovery, and the local it binds is a name for an
   object rather than a pointer variable anyone stores through, so the alias
   map now records it as such.

   The value of an alias followed from that. An alias is a name for a place,
   and the *value* of such a name is the place's address -- which is not
   ownership: nothing is read by taking an address, no focus is opened, and
   whoever accesses through it still has to hold the permission. The old
   refusal ("whose place would have to escape") was inherited from a model in
   which a field's address could only be got by opening it. Aliases may now
   also be built out of other aliases, which is what a cast out to an initial
   member and back is made of.

   That round trip exposed the one place where a lemma is not enough.
   `add_sub_wrap` says `(p +! n) -? n == p`, but the Pulse frame matcher
   compares addresses as terms and does not call the solver, so a focus
   emitted at `((o +! off_in) +! off_x -? off_x) -? off_in` will not match
   ownership held at `o`. The cancellation therefore happens in the emitted
   text: subtracting an offset from an address that is syntactically an
   addition of that same offset just removes the addition.
   `struct_first_field_cast` and `struct_transitive_first_field_cast` are
   ported on that basis and translate with no admits at all -- including the
   two round-trip functions, which in the old model needed hand-written ghost
   `rewrite` bridges to re-address every cell the write touched, and in Palow
   need nothing, because the recovered pointer *is* the original address
   rather than a second name for it.

   `test/func_pointer` was the single largest pocket of annotations written
   against the old model -- 19 admits and 9 dropped contracts, a third of the
   whole backlog -- and porting it turned on three things at once.

   The first is a naming decision. Palow used to append the `__fp` wrapper to
   the function's own module, which meant a caller that only ever calls `g`
   directly still depended on the wrapper, and meant the wrapper had a
   different name in the two models. It now gets its own `Funcptr_<g>` module,
   which is what the old emitter already called it, so a `_refine` that names
   `Funcptr_add.func_add__fp` is the same text under either model.

   The second is that a hand-written fragment does not have to be duplicated
   just because the two models spell a library differently. An F\* module
   containing nothing but `include Pulse.Lib.C.Palow.FnPtr` re-exports every
   name in it, so a test can say `Fp_shim.is_valid` once and `#ifdef` only the
   two-line shim. The same trick names the two models' `int32_t` and its
   points-to predicate -- the old model's is a generated `Typedef_int32_t`,
   Palow's is `FStar.Int32.t` with no predicate at all -- and with that, some
   two hundred references collapse to one conditional. Where a fragment is
   pure scaffolding for the old model, an `_fp_ghost(...)` macro that expands
   to `_ghost_stmt(...)` only when `PALOW` is not defined removes it; a macro
   *around* an annotation works because clang resolves a macro argument's
   source range back to its call-site spelling, which is what PAL reads.

   The third is a genuine bug, and it is the seventh silent weakening this
   exercise has found. A slot remembers which function a pointer variable is
   known to hold, so that a call through it can be emitted as a direct call.
   That fact survived an `if` arm and was not joined, so a function that
   assigned `add` in one arm and `subtract` in the other emitted an
   unconditional call to whichever arm ran last -- code that would have
   verified and been wrong. It now joins to "unknown", the call is refused with
   a reason, and the count went up rather than down. The rule this confirms is
   the one the `_live` audit produced: any field that records *what I am
   currently holding* has to be saved and restored in both `tail_arm` and
   `branch`, and joined in both the `if` and the `switch` join.

   Two smaller emitter fixes came with it. `defined_names`, which decides a
   module's `open`s by reading the first word of every column-zero line, was
   reading spliced Pulse the same way -- and spliced Pulse is not indented the
   way generated code is, so a contract clause `requires ...` published
   `requires` as a name that module owned, and a continuation line `let x = e
   in` published `x`. Both made every other module open the splice, which F\*
   reports as a recursive dependency. A defined name now has to follow an
   actual modifier and may not sit on a line that continues a `let`. These
   only surfaced once the spliced modules stopped being dropped wholesale.

   A `__fp` wrapper is now also built for a function with a `_consumes`
   parameter. Nothing about the flat shape objected to it; the restriction was
   inherited from before the witness tuple existed. This is what a destructor
   stored in a vtable needs -- `void (*destroy)(struct itemx *)` whose
   implementation frees its receiver -- which is the shape `test/dpe` uses.
   `func_pointer` is down to 12 admits and 2 dropped contracts, and what is
   left is honest: calls through a pointer whose target is genuinely not known
   at the call site, and four uses of the old emitter's `$unfold` antiquotation.

   Four more tests came off the old-annotation backlog, and between them they
   say what the two models' pointer algebras cost to translate between.

   `container_of` existed to exercise the *pair* of inverse lemmas the old
   emitter generates for every field of every structure -- `container (proj p)
   == p` and `proj (container r) == r` -- one `container` symbol per field
   kind, aggregate, scalar, pointer and inline array alike. Palow generates
   none of them. A field's address is the structure's address plus the field's
   offset and the recovery is the wrapping subtraction of that same offset, so
   the left inverse is `add_sub_wrap`, one axiom covering every field of every
   structure at once, and it holds for the array field and the by-value
   aggregate field with no more said. That is the clearest case so far of the
   model doing in one line what the old one had to generate per declaration.

   The interface exposes the right inverse, `(p -? off) +! off == p`, in its
   non-underflowing form with `off <= addr_of p`. `sub_wrap_add` follows from
   the address formulas and `ptr_ext`. With word-wrapping addition, it is not
   correct to claim that the inverse fails at NULL: modular arithmetic can
   round-trip there too. An arithmetic round trip alone does not supply
   ownership of an enclosing object. `container_field_read` -- the ownership
   move at the heart of MsQuic's `QuicAckTrackerOnAckFrameAcked`, where a caller owns a
   structure through a pointer to its embedded field and then reads that field
   back through the original pointer -- now states the premise in its own
   contract, as a `pure` fact about the field pointer it was handed. That is
   non-underflowing case used for a field in a real enclosing object. Both
   tests translate with no admits.

   `fnptr_slprop_spec` needed no model work at all, only the shim the
   function-pointer port introduced: one `_include_pulse` naming "a `_plain
   int32_t *` holding zero" in each model's vocabulary, and the rest of the
   file is shared.

   `refine_uninit` turned out to be an emitter gap rather than an annotation
   one. `_refine_uninit` attaches a claim to storage the callee is handed
   *unwritten*, and Palow refused it on the grounds that an uninitialised
   points-to has no value for the claim to be about -- which is true, and is
   exactly why `$(this)` there can only mean the pointer. It is now translated:
   stated beside `<t>_pts_to_uninit`, on the way in only, since on the way out
   the storage holds a value and the predicate it qualified is gone. A
   `_refine_uninit` on a parameter that is not `_out` is reported rather than
   dropped, because there is no unwritten points-to for it to sit beside.
   Supporting it needed one fact the model did not have: unwritten storage is
   still storage, so `<t>_pts_to_uninit a` implies `a` is not NULL. That is
   what makes a `_out` parameter refined to be NULL vacuous rather than merely
   unprovable, which is what the test checks.

   Two things the count was saying wrongly have been separated out. A
   function declared in a header and defined in some other translation unit
   was being reported as an admitted body, which made the coverage number
   blame the translation for six functions it was never given any C for.
   There is nothing to verify about such a declaration: its contract is the
   promise the other half of the link makes, and the honest thing is to assume
   it in so many words. It is now emitted as `assume (pure False); unreachable
   ()` -- the same shape the existing emitter uses -- behind an `(* external:
   the contract is assumed *)` marker, and counted in a column of its own.
   Stateful external declarations are `divergent` unless explicitly `_total`:
   an absent implementation supplies no termination argument. This effect
   propagates to callers and is identical in the generated `.fst` and `.fsti`.

   `_refine_value` is translated. It is the annotation that says a pointer's
   invariant is not about the pointer but about some abstract value the
   invariant itself quantifies over -- a list of the elements reachable from a
   list head, the specification-level state of a DPE context, the validity of
   a function pointer stored in a field. Palow had been refusing it on the
   grounds that "it binds a name the contract machinery does not carry", which
   was true and is now false: the binder becomes an erased implicit on the way
   in and a fresh existential on the way out, exactly like the value of a
   pointee, and the clause itself follows the same split as every other
   refinement -- an `_slprop` is ownership and stands beside the points-to,
   anything else is a proposition and goes under a `pure`. That took seven
   contracts off the dropped list, including `func_pointer`'s cross-function
   dispatch through a struct field.

   It also revealed a limit worth recording. The name a `_refine_value` binds
   is in scope only inside the refinement that introduces it, so a function
   cannot relate that abstract value to its own arguments or result -- which
   is much of the reason to have one. Putting it in scope is a front-end
   change that would affect the existing emitter too, so it is left alone
   here; `inline_array_aliasing` states its aliasing claim in C instead, as an
   equation between two field reads, and that spelling is dropped and counted
   under the field-through-a-pointer gap rather than weakened in silence.

   Reading a union member is now allowed where the function's own
   `_requires` says that member is the live one. C says a union holds one of
   its members at a time and that reading a different one is not reading what
   you wrote, so the emitter had allowed the read only where it had put the
   value there itself -- which left every function that receives an already
   populated union unable to touch it. `u.m._active` translates now: Palow's
   union value is a tagged sum, so "which member is live" is which
   constructor the value was built with, and the clause is a discriminator
   applied to a value the contract already carries. The body then has a fact
   where it needs a shape -- the ownership in hand is stated at an opaque
   value and `focus` wants it stated at the constructor -- so the read is
   preceded by a `rewrite` between the two, which is sound exactly because
   the `_requires` said so and is unreachable without one. A claim under an
   implication or a disjunction is deliberately not collected: that is not
   something the body may rely on unconditionally.

   Two things fell out of doing this. A union nested in a struct was not
   reachable at all, because the step that opens whatever aggregate holds a
   place only opened struct-typed fields; and the lines closing that
   aggregate were being dropped on the union path, which would have left the
   struct in pieces past the end of the statement. Both are fixed, and
   `union_test2` -- five spellings of the same read, through a value, a
   pointer, a nested struct, and an alias to the nested union -- translates
   and verifies with no admits.

   Recursion works. A `_rec` function carrying a `_decreases` measure now
   comes out as Pulse's `fn rec ... decreases (...)`, and its own body may
   call it. Everything needed was already there -- Pulse has total recursive
   functions, the IR carries `is_rec` and the measure -- and all that was
   missing was to stop the cycle-breaking machinery from treating the
   self-edge as a cycle. That machinery exists for the real problem, mutual
   recursion, which the per-declaration module layout has nowhere to put: two
   functions that call each other would have to be emitted as one definition
   in one module. Direct recursion needs none of that, so a function whose
   measure translates is excused from it, its self-edge is dropped before the
   sort sees it (a module never opens itself), and a call to itself is no
   longer refused. Recursion without a measure still is, which is the honest
   answer: C gives nothing to prove termination with.

   The measure has to be written in specification arithmetic --
   `(_specint) hi - (_specint) lo`, not `hi - lo`. This is the same rule
   Palow applies to every contract: machine arithmetic in a specification is
   refused because `Int32.v (a + b)` is not `Int32.v a + Int32.v b`, and a
   measure is a specification. It is a rule worth keeping here even though a
   `decreases` clause carries no meaning of its own, because a measure read
   with wrapping arithmetic can decrease when the real quantity does not. The
   existing emitter accepts the same spelling, so `rec_fn` and
   `recursive_functions` say it once for both models.

   Assertions got three things they were missing. `_assert(u.m._active)`
   works now: a contract can read a union's tag straight off the value it has
   a binder for, but a body deliberately keeps no binders, so it names the
   union's current value the only way it can -- asserting the ownership it
   already holds, binding the witness, and applying the discriminator to
   that. `_assert(false)` works, which sounds trivial and is: C has no
   separate notion of truth, a condition is a number and holds when the
   number is not zero, and the fallback had only ever accepted `_Bool`. And
   a `_let` function may be named in an assertion, which is not making a call
   -- a `_let` is an F\* term, nothing runs -- so it reads as the term it is,
   with specification-typed arguments translated as mathematical values
   rather than machine ones.

   Doing that turned up a rule applied one place too widely. Signed machine
   arithmetic is refused in a specification, because `Int32.v (a + b)` is not
   `Int32.v a + Int32.v b` and a contract boundary offers nothing to rule the
   overflow out. But the *body* of a `_let` or a `_pure` function with its
   own `requires` is not a boundary: F\* checks that body under the
   precondition, which is exactly where such an obligation is discharged. So
   those two bodies now allow it, and `double_int_spec(int x)
   requires(int_fits((_specint) x + x))` is an F\* definition rather than a
   function nobody may mention.

   Calls through a function pointer held in a struct or union field work
   now, which is to say dispatch tables work. There are two ways to know what
   the code at an address does, and both were only being looked for one level
   up. The first is that the emitter watched the store: it already remembered
   which function a *local* held, and a vtable is a struct whose fields are
   code pointers, so the record became per-field -- keyed by the path within
   the slot, the empty path for the slot itself. A brace initialiser is read
   out the same way, since `struct ops o = { .op = add };` is a dispatch
   table written in one statement. Nothing is loaded at such a call: knowing
   the store means the address is the decay, and passing the decay rather
   than a load keeps `is_valid` and the callee the same term, which is what
   slprop matching needs.

   A watched store is only good until something else may have written the
   place, so the record is dropped wherever that can happen (#668): at a call
   given the place's address at a non-`const` type that can hold a pointer, or
   given any pointer that may lead there; at a store through a pointer; on
   both sides of a loop, for everything its condition or body may write; and
   after an arm of `?:`, `&&` or `||`. Which block a place holds is recorded
   the same way and dropped with it. A callee that ensures `*p == _old(*p)`
   is taken at its word: the record of what `p` points at stays. The call is
   then made through the pointer's current value if a validity is held for
   it, and refused as "a call through `fp`, whose target is not known here"
   if not.

   The second is that the contract said so. A spliced ownership `_refine` on
   a function-pointer parameter was already taken at its word; a spliced
   `_refine_value` on a pointer is now taken at its word too, and that is
   exactly the shape a vtable's invariant has -- the struct's value is
   quantified over and the clause says what the code in its fields does. Here
   the field *is* loaded, and the load is what makes it work: it is the
   identity on the state and carries a `rewrites_to`, so the address handed
   to `call_div` is the term the `is_valid` in context is stated at.

   Two smaller things fell out. `union u; u.m = x;` needed a way to make a
   member active starting from storage that has never held anything, so
   unions now generate a `switch_uninit_<m>` beside `switch_<m>`; the proof
   is the same one, since only the length of the storage is used. And
   ownership stated at a `_plain` `_consumes` parameter was being restated on
   the way out, which is wrong -- the caller handed it over for good. There
   is no points-to to read that off, so the mode is now consulted directly,
   and validity gathered at an indirect call through such a parameter is put
   down rather than left over.

   A local struct is built one field at a time, and between the first
   assignment and the last it is neither storage nor a value. The focus
   operations cannot say that -- a focus opens a value and puts the same
   value back -- so the object is *scattered* into its fields' storage on the
   first write and *gathered* back into a value on the last, with each field
   in between written through its own address and nothing open around it.
   Both halves are generated per struct and both proofs are a single
   `unfold` or `fold`: `_pts_to_uninit` was already field-by-field, which is
   the whole reason this works. A third operation, `_gather_uninit`, is the
   way back for an object that went out of scope half-built -- each written
   field gives its value up on its own and what is left is the storage the
   local started with.

   A field that is itself a struct is filled the same way. `h.list.next = x`
   on storage still being filled cannot focus `list` -- that needs `h` to be
   a value -- so `h` is scattered and `list`'s own storage becomes a slot of
   its own, scattered in turn; when `list`'s last field is written it is
   gathered, counts as written in `h`, and may complete `h` in its turn.
   Before this, such a write focused the outer field anyway and failed in
   F* with nothing said by the translator. And where an author's ghost step
   has already taken the object apart -- typically a contract predicate
   that hands over some fields as storage and others with values -- the
   `$scattered(struct T) $(p)` hint says so: the writes then fill the
   remaining fields by address without scattering again, and the object is
   gathered only if every field gets written. Its closing form is
   `$gathered(struct T) $(p)`, which says the author's own ghost step has
   made the object whole again: without it the emitter would go on treating
   the object as a heap of fields, and the next write through it would be
   lowered as a write into storage that the author's gather has already
   consumed. The other closing form, `$released(struct T) $(p)`, says the
   author's step has taken the pieces back *without* making a value --
   typically to hand the object on as raw storage -- and the emitter simply
   forgets the object: nothing is emitted, and a piece the step did not
   consume is still in the context for Pulse to reject. A branch carries all of this: which fields of each slot have
   been written, which objects are scattered one level further in, and the
   slots standing for a nested field's own storage all cross the join, and
   the two arms must agree on them. Without that, the code after the join
   started the fill over, scattering storage that was already out of its
   parent. `test/nested_scatter` covers all of it.

   This is what the old model's source-level `$unfold-uninit` was for, so
   under `PALOW` that annotation is now a no-op macro in the one test that
   uses it. One wrinkle came with it: a validity seeded for a function stored
   into a struct field, and then handed to a call inside that struct, comes
   back stated at whatever value the callee's postcondition binds. The term
   that was seeded is no longer a term in scope, so such a fact is put down
   by shape rather than by name -- but only that one, since a validity the
   contract granted has to survive to the end.

   The two linked-list tests come off the backlog. Their predicate is a
   recursive `is_list` written by hand in inline Pulse, and it turned out to
   be almost model-independent: what it needs from the model is "the object
   at this address", "the right to free it", and "a points-to rules out
   null". Naming those three once behind `#ifdef PALOW` keeps a single copy
   of the predicate and its three ghost lemmas, which is the honest way to
   read the result -- the reasoning is the same, only the vocabulary moved.
   Palow now generates a `_pts_to_not_null` per struct for the third, which
   is worth having anyway: a predicate over a linked structure is exactly
   where the null case has to be ruled out, and the caller has no reason to
   know which field sits at offset zero. (Any field with a lemma of its own
   will do, not only the one at offset zero: it shares the struct's
   provenance, and null has none.)

   Two front-end things had to give. A `_letimpure` accessor -- `_elements_of(l)`,
   the list `l` denotes -- is impure by construction and has no F\* definition
   to call. The old model emits it as a `ghost fn` with `requires pure False`
   and calls it inside its `with_pure` notation: a way of writing a value that
   cannot be computed. In Palow the value is already bound, as the erased
   implicit the parameter's `_refine_value` quantifies over, so a call to such
   an accessor is read as a mention of that binder. This is also the answer to
   the scoping limitation recorded above: the binder cannot be named directly
   in the function's own contract, and `_letimpure` is the name for it.

   And a `_refine_uninit` reached above a pointer rather than below it was
   dropping the whole contract. Where the annotation sits says which storage
   it is about: below a pointer it is the pointee's, which an `_out`
   parameter is handed and which any other pointer parameter really would be
   losing; above one it is the object's own, and a parameter passed by value
   has none. There is nothing there to say, so nothing is lost by not saying
   it -- which is what the old translator does with it too.

   String and compound literals get the treatment C's storage-duration rule
   asks for. A literal is an object with static storage duration, so what the
   expression denotes is nothing more than an address: `literal_addr xs` in
   the pointer layer, indexed by the contents rather than by the occurrence,
   since C leaves it unspecified whether two identical literals share storage
   and a program may rely on neither answer. Deliberately no writable
   ownership comes with it. A literal is read-only and shared, so a `_plain`
   parameter can still receive just the address, while a read-only `_array`
   parameter receives a fractional share of the ordinary `array_pts_to`.

   That share is assumed *per literal*, in the module that uses it, as an
   `acquire_literal_<n>` beside the function -- the same device an immutable
   global's `acquire_var_*` already uses, and read back with
   `literal_share_drop`, which is proved rather than assumed. Each assumption
   names the element type's own representation and one literal's contents, so
   it says one true thing about one piece of static data. The permission is
   existential: the model is a hidden static token for each literal that gives
   out 1/2, then 1/4, then 1/8, and so on, so the total ever handed out stays
   strictly below 1.0R. Gathering shares can therefore never produce the full
   permission required for a write, and no `freeable` authority is produced.

   It is *not* a single trusted library function taking the element's
   representation as a parameter. Such a function is false: `array_repr`
   conjoins `t_repr` at every element, so instantiating it with a relation no
   byte string satisfies makes the postcondition `pure False`, derivable from
   `emp` -- and a `_ghost_stmt` can write that instantiation in C. Keeping the
   representation out of the parameters is what makes the assumption a
   statement about this program rather than a claim about all possible ones.

   That is a deliberate divergence from the old model, which stack-allocates a
   fresh array, copies the literal into it, and frees it after the call. That
   works for mutable `_array` parameters, which really do need writable
   storage, but it hands a read-only callee a writable object where C has a
   read-only one, and it gives the literal automatic storage where C gives it
   static. Read-only literal calls now take a share; calls that only
   need the address -- a returned name, a `_plain` argument, a `switch`
   selecting one of several names -- still translate as `literal_addr`.
   Array-to-pointer decay became
   the identity in the process, which it already was for every other array:
   Palow names an array by the address of its first element, and the
   ownership, which is what really differs between the two, is not part of
   the value.

   A local fixed-size array whose initializer is already a constant sequence is
   filled by one emitted call to the generated array-fill recursion for that
   element type and length. The argument is the same `const_seq_with_len [...]`
   term used for immutable array globals, including the implicit NUL and any
   trailing zero-fill clang put into a string or brace initializer. The helper
   still writes each element in Pulse, using the ordinary focus / write-uninit /
   unfocus path, but the function body sees the post-state as a plain
   `array_pts_to ... (const_seq_with_len [...])` rather than as a chain of
   `Seq.upd` over `option` cells. If any element is not a `const_expr`, the
   emitter keeps the old per-element assignment path.

   A struct field whose type is an array now decays like any other array: to
   the address of its first element, which under Palow is the field's own
   address. Nothing is read by taking one and no ownership changes hands --
   whoever accesses through the pointer still has to focus the field out of
   the struct, which is where the obligation belongs. That is the whole of
   what the old model needed a decayed handle for, and it comes out as
   arithmetic rather than as a different kind of value.

   Emitting those bodies exposed a gap that had been hiding behind them. A
   `_plain` pointer parameter owns nothing by itself: whatever ownership it
   has comes from a `_refine_value`, and the all-or-nothing contract drop
   takes that away along with everything else. A body that went on
   dereferencing such a parameter was asking Pulse for ownership its own
   signature no longer stated -- a generated file that fails rather than a
   weaker one, which is the one outcome the measurement discipline does not
   allow. Parameters are now tracked by whether the emitted `requires` really
   owns the pointee, and a dereference of one that it does not is refused and
   counted. A contract with hand-written ownership in it is taken as a grant
   over everything, which is the same trust a spliced clause gets everywhere
   else: what a `_preserves` written in Pulse covers is the author's business
   and not something Palow can read.

   `free` had one more case than the block bookkeeping knew about. A block
   is something this body allocated and can therefore see the size of; a
   `_consumes _allocated` parameter is a block someone else allocated and
   handed over, and its size is already written into the signature as a
   `freeable`. The two are the same obligation reached by different routes,
   so the emitter now recognises the second as well: a `free` of such a
   parameter forgets the typed view, reveals the bytes underneath, and
   returns them. That is what a destructor is, and until now every
   destructor in the suite -- `sum_and_free_point`, `destroy_impl` -- was an
   admit for want of it.

   A struct's two predicates. C's `struct simple { int x, *y, **z; }`
   describes three fields but four objects: the struct, `*y`, `*z` and `**z`.
   Palow's `_pts_to` is deliberately the first of those and nothing else -- it
   says which bytes the object occupies and what values they encode, and a
   pointer field's value is an address, not an object. That shallowness is
   load-bearing: it is what makes a byte-level view of the same storage agree
   with the field-wise one, and it is what lets a struct be an array element
   or a union member at all.

   But almost every C struct holding a pointer means to own what it points at,
   and a function taking one has to be able to say so without writing the
   conjunction out by hand. The old model answered this by folding the two
   together -- one generated predicate that owned the fields *and* everything
   reachable through them, against a flattened record of all their values.
   Palow keeps them apart instead. Each struct now also gets an `_own`
   predicate over its *value* rather than its address: `_own x p s` claims the
   objects the pointers in `x` reach, and `s` records what is in them. The
   two are independent conjuncts, which is what makes deep ownership optional
   -- holding a bare `_pts_to` is still a legitimate and much cheaper thing to
   do -- and it is also the only way the two can carry different fractional
   permissions, which is what sharing a structure while mutating through one
   of its pointers needs.

   Three kinds of pointer field own nothing, and that they are a *question* at
   all rather than a projection is the interesting part. `_plain` says the
   field is a bare address; `_core_ref` says the pointer exists to break a
   cycle and carries no predicate by construction; an array pointer points at
   an extent nothing here knows, so there is no amount of memory to claim. A
   `_nullable` field is excluded for a different reason: its ownership is
   real but sits behind a guard, and an unconditional conjunct would be a
   claim about a null pointer. The walk follows a chain of owned pointers as
   far as it goes -- `**z` is two objects, and the second one's *address* is
   the first one's *value*, which is why an item's address may mention the
   record being defined -- and stops at a struct or union, claiming its
   `_pts_to` but not what it in turn points at. Following that would need the
   pointee's module, which for a mutually recursive pair does not exist yet,
   and would make a self-referential struct's predicate infinite. Stopping is
   the same choice C makes when it asks for a forward declaration.

   A by-value embedded struct is different from a pointee: its layout is
   already part of the parent, and following embedded fields cannot form a
   cycle. Its `_own` is therefore a conjunct of the parent's `_own`, with a
   nested ownership record and the same fractional permission. No second
   claim is made on the embedded object's bytes. Calls receiving `&s->child`
   borrow that conjunct; direct accesses through `s->child.p` open the
   enclosing ownership records in order and restore them in reverse order.
   Contract projections follow the same nested records. Read-only field
   borrows restore the original record term, rather than an eta-expanded
   reconstruction whose matching key differs after a conditional join.
   Mutable borrows restore ownership at the current record value, captured
   from its points-to after the embedded field has been put back. Later
   accesses likewise use the current value rather than the entry-state
   record. An explicit ownership join keeps a mutated record and its `_own`
   witness together across a conditional; `$&(*p)` names the pointee's
   storage in that clause without reading it.
   `_plain` embedded fields still contribute no ownership.
   `test/embedded_struct_own` verifies calls, direct reads and writes, two
   levels of embedding, arrays, conditional single- and multi-field borrows,
   and accesses after mutable embedded borrows;
   `test/embedded_struct_own_plain` rejects a call that needs ownership the
   plain field does not provide.

   A contract states both halves, and a body opens the second one when it
   needs it. A struct pointer parameter now carries `_own` alongside
   `_pts_to`, which is what makes the two models comparable
   annotation-for-annotation: the old one's single generated predicate owned
   the same objects, just folded into one. The interesting half is the body.
   Deep ownership is held *folded*, because that is the form a contract
   states and a call passes; a statement that reaches through a pointer field
   scatters it, uses the pieces, and gathers them back before the statement
   ends. Bracketing it per statement rather than per function is what keeps
   every branch, loop and call seeing the same shape, and it costs nothing at
   runtime because both directions are ghost.

   The item names do the addressing. `_own`'s record is named after the path
   that reaches each object -- `z` for what `s->z` points at, `z_1` for what
   *that* points at -- so resolving an access is a walk of the same shape over
   the expression, and `**s->z = 42` comes out as a field read, a pointer
   read, a write, and the two ghost brackets around them. The parameter is
   the only root a walk starts from: what a struct reached any other way owns
   is not something this signature states, and saying so is the same refusal
   as everywhere else in the emitter.

   A refinement on a struct *declaration* is a fact about every value of that
   type, and it was being thrown away. `struct _refine(this.x == 1) b` says
   something true of every `struct b` anywhere -- a parameter of that type, a
   pointee of a pointer to it, a callback that takes one -- and until now
   Palow could only report that it had nothing to do with it. That cost the
   by-value case everything: a struct passed by value owns nothing, so the
   refinement is the only thing its contract could possibly say, and dropping
   it left `read_positive` with `requires emp` for a function whose whole
   point is that its field is positive.

   The machinery for stating it already existed -- a `_refine` written on a
   parameter goes through the same path -- and what was missing was only the
   collection step and one question about what `this` means. On a by-value
   parameter it is the value, which is what the existing path already does.
   On a pointer it is the *pointee*: the declaration writes `this.x`, not
   `(*this).x`, because it is talking about the struct and not about whatever
   happens to hold it. So the clause is bound at the pointee's type and to the
   pointee's value term, which differs at the two ends of the contract exactly
   as the pointee itself does. `on_b` and `apply_b` in `refine_fnptr` now
   carry the refinement through an indirect call, which is what that test was
   written to check.

   The generated ownership then needed two corrections before it could be
   widened. The first is that `_plain` suppresses it. `_plain` says the
   declaration's ownership is the author's business, and it is as often
   written on the typedef that names a struct as on the struct itself; both
   spellings now suppress the generated predicate, because otherwise a
   hand-written `_refine` and a generated `struct_X_own` would claim the same
   memory twice. The second is that a struct passed *by value* also gets the
   deep ownership: the pointers it holds are the same pointers whether the
   struct arrived by value or through an address, and a by-value parameter had
   no way to say what they reach.

   The pointers that reach an extent rather than one object can now be owned
   too. An `_array` field contributes `array_pts_to` over a sequence whose
   length the predicate deliberately does not fix -- a struct that knows its
   own length says so in a `_refine`, and that refinement is a clause about
   `Seq.length` of this very sequence, so pinning it in the predicate would be
   saying the same thing twice in a place where a struct without such a
   refinement could not follow. `b32_struct` and `mixed` now carry their
   arrays' ownership through every call.

   That last change was what first made the deep predicate's matching
   fragile, and the fix is worth recording because it is a general hazard. A
   struct field's general unfocus hands the struct back as a record rebuilt
   field by field, which is the original only up to eta. F\* proves that
   without complaint, but Pulse finds `struct_X_own` in the context by
   matching on the struct *value*, and a rebuilt record does not match
   syntactically. Reading through an array field therefore now closes with the
   field's read-only unfocus, which returns the struct at the very value it
   had.

   An `_array` field's ownership is then something a contract can read. Its
   sequence is the only place its length can come from, so `this.x._length`
   is `Seq.length` of the ownership record's field, and `a.x[i]` is
   `Seq.index` of it -- neither is in the struct's *value*, which holds only
   the pointer. The ownership record is looked up by the struct's value term
   rather than by the parameter, because that is the one spelling the three
   ways of naming a struct -- by value, through a pointer, or as `this` in the
   struct's own `_refine` -- all agree on. A loop invariant gets none, since
   it binds a fresh value whose ownership it has no name for yet, and says so.

   A body can reach the same storage. A subscript of an `_array` field reads
   the pointer out of the field and focuses the extent the deep ownership
   claims, inside the same scatter/gather bracket the pointer fields already
   used -- widened here to a struct passed by value, whose value term is the
   parameter itself. One gap showed up doing it: a `return` is not routed
   through the statement emitter, so whatever the returned expression unfolded
   was never folded back, and the frame release that follows is stated in
   terms of the folded predicate. It closes explicitly now. All of
   `refine_struct` -- `b32_arr`, `set_elem`, `copy_elem` -- has a real body and
   a real contract for the first time.

   A follow-up found the same mistake in three places. An annotation is as
   often written on the typedef that names a struct as on the struct itself,
   and resolving a typedef is not the same as looking past the `_refine` the
   typedef carries: `array_test`'s `b32_struct` is exactly `refine_struct`'s,
   spelled the other way, and it got no ownership, no contract and no body
   because three lookups stopped at the annotation instead of the struct
   under it. They peel now, and `array_test` is down to its one untranslated
   allocation.

   Taking an address had been conflated with reaching through one. `&p->f`
   reads nothing, so it needs no ownership at all -- an address in Palow is
   inert until a points-to for it is produced, and an access through it asks
   for that separately -- but it went through the same path as an access and
   so demanded that the function hold `*p`. There are two questions here, and
   there are now two answers: one for an access, which must know the storage
   is held, and one for arithmetic, which must not care.

   Union subobjects follow the same rule. Every arm starts at the union's
   own address; fields inside an arm add their ordinary struct offsets.
   Bodies, contracts and proof antiquotations all use that arithmetic.
   `union_member_address` checks nested field arguments, mutable borrows and
   address equalities without selecting a live arm merely to name its
   storage. An access still needs the arm's ownership: the negative companion
   rejects reading beyond the live scalar through a pointer to another arm's
   tail. Forming addresses does not duplicate overlapping ownership.

   `containing_record`'s `value_proj_null_fires` is the case that shows why it
   matters, and it also shows the model doing without something the old one
   needed. Recovering a first member's address from a structure pointer has to
   preserve null, or an intrusive list walk could never detect its terminator;
   the old model emitted a `proj_null` axiom per field to say so. Palow emits
   nothing: the projection is `p +! 0sz`, and that a zero offset moves no
   pointer is arithmetic the model already knows.

   An `if` can carry an `_ensures`, and until now Palow dropped it: Pulse
   computes the join of an `if` by itself, so an annotation that says only
   what is live is a check and not a necessity. An annotation that states
   *ownership* is a different thing. A function-pointer local assigned a
   different callee in each arm has no common description that the emitter can
   invent -- each arm knows a concrete function, and only the author's own
   words say what the two have in common -- so the annotation is the join.
   Palow now emits it, with one caveat learned the hard way: Pulse does **not**
   frame an `if`'s annotation. Anything live and unmentioned is left over, so
   the emitted annotation has to be the whole state at the join, which is the
   author's clause plus the generated frame for everything they did not speak
   for. Which slots the author spoke for is read off the `$&(x)` antiquotations
   in the clause; an `$(x)` is a *read*, and a read still needs the frame to
   say what is there.

   Validity is the resource that makes this worth doing. `is_valid` is carried
   by no points-to -- the bytes of a code pointer say where the code is, not
   what it does -- so before this milestone a call through a local whose target
   was decided by a branch could not be translated at all. Now a clause that
   speaks for such a local is what makes the call possible, and the validity it
   establishes is recorded as held by the body and put down at the end with
   everything else. Because the clause binds a fresh name for what the slot
   holds, a validity that was seeded at a concrete function is no longer
   spelled that way once the clause has been proved, and it has to be put down
   by inference rather than by name.

   C11 makes a compound literal an lvalue, which is why a named constant is so
   often a macro expanding to one, and why the base of a member access is so
   often a literal rather than a variable. Palow had been sending such a read
   down the same path as any other field access, which asks for an address and
   finds none. A structure is a record value here, so the read is simply the
   projection -- no address, no ownership, nothing to focus. The literal's
   record has no type of its own, so the projection has to say which record it
   is, and an ascription does that.

   The same lvalue-with-no-name shows up as an argument, and there it is a
   string literal. A `_plain` parameter is content with the literal's address
   and asks for nothing else, which is what `literal_addr` has always given it.
   A read-only `_array` parameter wants the elements but not the right to
   write them, so PAL now emits a per-literal `acquire_literal_<n>` and lets
   the callee consume and preserve the resulting fractional `array_pts_to`. A mutable `_array`
   parameter still gets storage exactly as a declared local array would:
   allocate, write the elements, free it with the rest.

   Two of the tests whose hand-written Pulse was written for the old model are
   now written for this one, and what they had to say came out shorter. PAL's
   `_arrayptr` names an interior pointer, and the old model needed a predicate
   relating it to the array it came out of -- `arrayptr_pts_to p arr`, plus
   arithmetic about `offset_of` on both. Here a pointer *is* an address, so the
   cell an accessor returns is `table +! (sizeof(E) * idx)` and that equation is
   the whole postcondition; and a function handed an interior pointer is handed
   a run of cells starting at it, which is the ordinary array contract with a
   `_requires` saying the run is not empty. Both dropped contracts became real
   ones, and `set_x_via_ptr` got a body.

   That last one also uncovered a plain bug. `p->f` where `p` is an array
   parameter is `p[0].f`, and the code that says so was focusing the element
   out of `*p` rather than out of `p` -- so it asked for the subscript of a
   dereference and refused itself. No test had reached it before.

   The `weaken_generalize` test moved over too, and it is the first one whose
   hand-written Pulse is a *specification* rather than a proof step: it gives
   two functions with different contracts a single common interface, so that
   one caller can invoke either through the same pointer. The old model's
   version of this needed `Pulse.Lib.C.FuncPtr.weaken` and a `prevent_lifting`
   wrapper around the postcondition it had to re-establish; this model's
   `weaken` does not, so the four witness-map lemmas became bodies that do
   nothing. The one thing that did need care is that a function pointer here
   may carry more than one `is_valid` at once -- one at the wrapper's own
   contract, from the store that put the address in the slot, and one at the
   common contract, from the `weaken`. Dropping the second cannot be written
   `drop_is_valid _ _ _`: with two candidates in the context the underscores
   have nothing to pick by, and the proof state names both. Naming the
   predicates is enough. All three of its dropped contracts and both of its
   admitted bodies went away.

   `ghost_fnptr` was the largest backlog entry and moved over almost
   mechanically, which is itself the interesting part. Its subject is the
   *witness* a function-pointer wrapper quantifies -- the erased data a callee's
   contract needs that its arguments do not carry -- and the old model splits
   that witness in two: an "elim" half, one component per pointer argument
   whose existential the wrapper had to eliminate, and a "ghost" half, one per
   `_ghost_arg`. Palow has no elim half. A points-to is stated at an address,
   and an address is an argument, so nothing has to be existentially
   quantified to state the precondition; the witness is a single flat tuple of
   values. The weakening the test exercises pins two of its components, and
   what was `fst (snd y)` and `snd (snd y)` over a nested pair is now
   `Mktuple4?._3 y` and `Mktuple4?._4 y` over one. The identity post-coercion
   that `weaken` demands also loses its `prevent_lifting`, for the same reason
   it did in `weaken_generalize`.

   Two things fell out. A direct call to a function with `_ghost_arg`s was
   refused outright; in this model a ghost argument is an ordinary erased
   implicit at the end of the signature, and the caller's own points-to pins it
   by matching, so the refusal was never justified and removing it cost
   nothing. And a `_refine` written on a struct *field* -- which is how this
   test advertises that the `m` field of a `struct ops` is a valid function
   pointer -- turned out to be ignored silently. That is a real weakening of
   every contract mentioning such a struct, so the struct's module now says so.
   Eight of them exist across the suite, in `dpe`, `fnptr_spec` and here; the
   two bodies still admitted in `ghost_fnptr` are downstream of exactly that
   gap and of the allocator-null deviation.

   The other half of that field-level `_refine` then went in, because a note
   saying "not stated" is only worth having once it is as narrow as it can be.
   A refinement written on a field is an invariant of the struct *type*, so it
   reaches a contract exactly the way a struct-level one does: every parameter
   of the type carries it, with `this` standing for the field rather than for
   the whole struct -- `(reveal val_b).fld_n` through a pointer, `var_b.fld_n`
   by value. `test/refine_field` is the new acceptance test; its `twice`
   discharges an `int32` overflow obligation that nothing else in the contract
   could. What remains uncovered, and what the struct module's note now says,
   is narrower: the generated ownership does not *carry* the invariant, so a
   value of the type that arrives any other way -- a return, a local, a global
   -- does not have it. That is why `ghost_fnptr`'s call through a returned
   `struct ops *` is still admitted.

   The two `_core_ref` tests that use a back-pointer in executable code came
   next, and they are the clearest case yet of the collapse paying for itself.
   The old model stores a back-pointer as an untyped `core_ref` precisely so
   that `struct inner` need not mention `struct bar` -- and then has to convert
   at every use, with `core_to_ref` in the read direction and `ref_to_core` in
   the write direction. Here a `_core_ref` is an address and so is a
   `struct bar *`, so there is nothing to convert and the hand-written clause
   is the ordinary points-to at the address the field holds. Both tests came
   off the model-specific floor; `core_ref_use` had been counted there, which
   was wrong -- what the model deliberately does not have is `core_ref`, not
   back-pointers.

   Three emitter rules came out of it. A contract may now dereference a pointer
   *field* of a struct it owns deeply -- `$(*(b->myinner))` -- because the deep
   half already names the value behind every pointer field, which is the same
   route `_length` of such a field takes; this also sharpened the message when
   the field is a `_core_ref`, which by design has no such entry, from "a
   contract that dereferences a computed pointer" to the accurate "`.pb`, whose
   ownership the contract does not state". A body may dereference a local
   holding a pointer it loaded once out of such a field, opening the deep
   ownership exactly as a direct `*(s->f)` would -- and whether the local still
   holds that field's value is left to slprop matching, which is the question
   it is good at: the load carries a `rewrites_to`, so a body that had
   overwritten the field would be matching against the new value and fail. And
   a contract carrying hand-written ownership is now a grant over a *local*
   dereference too, not only over a parameter's -- the same trust a spliced
   clause already gets everywhere else, and without it a clause written about a
   back-pointer is unusable by the code it was written for.

   A refinement written on a struct type reaches a parameter that *points* at
   the struct, and until now it reached it at the wrong binding. `refinements`
   looks through a pointer -- `_allocated` is written on the pointer, so it has
   to -- and everything it found there was treated as a refinement of the
   parameter, with `this` bound to the parameter itself. For a refinement
   written under the pointer that is the wrong `this`: the clause says
   `this.buf._length`, meaning the struct, and asking which field an *address*
   owns has no answer. The emitter now splits the two by where the clause was
   found, and a clause from below the pointer is bound as a value at the
   pointee's type, which is what a refinement written on the struct declaration
   already got. This is why three of `dpe`'s structs looked as though the
   contract did not state the ownership of their own array fields: it did, but
   nothing was asking the right object.

   The other half is what `this` means when it is bound to a *field*. A field's
   value is what the struct's value holds there, and for an `_array` field that
   is an address, not the sequence behind it -- so `this._length`, which is
   very nearly the only refinement anyone writes on an array field, had nothing
   to read. The sequence is in the struct's deep ownership record, and the
   binding now carries it alongside the value: `this` is the address when the
   clause asks for the address and the sequence when it asks for the length.
   With both halves in place `authenticate_l0_image` and `engine_main` state
   the lengths of all five of `engine_record_t`'s buffers, which is the
   difference between a contract that can be called and one that cannot.

   The acceptance test gained a `_refine(this._length == 4)` on an array field,
   and with it a small divergence worth recording: in Palow the invariant is
   strong enough on its own to discharge the bounds obligation of `s->fixed[0]`
   in the body, while the old model has to be told again in a `_requires`. The
   test asks for it under `#ifndef PALOW` rather than hiding the difference.

   `calloc` is the allocator whose result can be read before it is written,
   and until now Palow only half believed it: the storage arrived with its
   bytes known to be zero, and the claim threw that away and took the block as
   write-only. For an array of scalars `array_claim_zeroed` already did the
   right thing, so what was missing was the two cases either side of it. A
   single object now claims the value directly -- `encode_zero 4;
   int32_t_claim p 0l` -- which is what `int *p = calloc(1, sizeof(int));
   ... *p == 0` needs and what no amount of a write-only view could give. And
   an aggregate now has a reason of its own: each generated struct that can be
   all-zero gets a `_repr_zero` lemma, proved from `encode_zero` at each
   scalar field and from the nested struct's own lemma below that, resting on
   one new fact at the byte layer -- that cutting up an all-zero range leaves
   all-zero ranges. A pointer field is deliberately not zeroable: C says
   `calloc` gives a null pointer, but null's representation is not fixed to be
   all-zero, and the model does not pretend otherwise.

   Two smaller things fell out of writing that down. A count C computes at
   compile time is still a count that is written down -- `calloc(1 + 0, ...)`
   is as fixed as `calloc(1, ...)` -- so the array allocator constant-folds it
   rather than demanding a `_requires` to bound something that cannot vary.
   And reaching a *field* of an element of an allocated block was emitting the
   element's focus without its opening: the closing lines were kept and the
   opening ones dropped, which for an ordinary array is no loss (there is
   nothing to open) and for a block whose elements may be uninitialised is the
   whole step. `a[i].f` on `calloc`ed storage now says `elem_maybe_get` before
   it says `_focus_f`. A *store* to `a[i].f` says so too, because it keeps the
   other fields and so needs the element to hold a value; the write-only view
   is for replacing an element whole. An element of a `malloc`ed block has no
   value until it is stored whole, and PAL refuses a partial access before
   that (`holds_value`). An array element may also be a struct with array and
   `_Bool` fields, whose zero is proved field by field (`zero_elem_proof`).

   A loop that changes such a block binds its elements in the invariant, at
   the block's length and with every element still holding a value. What the
   values are is for the `_invariant` to say. A loop that only reads the block
   leaves it to Pulse's frame, so the zeros stay known
   (`test/calloc_field_store`, `test/malloc_field_store_diag`).

   The allocator-null deviation shrank at the same time, and not by changing
   the model: where the function returns `void`, testing `malloc`'s result and
   returning early is what a C programmer would write anyway, and the six
   places in the test suite that did not do so now do. The checks verify
   unchanged under the old model too, so none of them had to be hidden behind
   an `#ifdef`. What remains is the case with nothing to return early *with* --
   a function whose whole job is to allocate and hand the block back -- which
   waits on a `_nullable` return type that neither model has.

   The other half of an allocation is who gets the block, and until now the
   answer was nobody. `_allocated` on a *return* type is the only vocabulary C
   has for a function that hands its caller storage to own and eventually free,
   and the emitted `ensures` was simply leaving it out -- every allocating
   constructor looked like it returned a bare address. That is the worst kind
   of gap, because nothing said so: a caller could not read through the
   pointer and could not free it, and the coverage count registered neither.
   The postcondition now says what the annotation says, in the same shape a
   parameter's ownership takes: an existential for the value the block holds,
   the points-to at full permission, and the `freeable`. Having named the
   value, the contract can also talk about it -- `*return` and `return->f`
   resolve through the pointee map like any dereference, a returned struct
   pointer carries the deep half its own pointers reach, and a `_refine` on
   the pointee type has somewhere to be stated.

   The caller side is the mirror image: a call to such a function starts
   tracking a block, checked and initialised from the start, since an
   `_allocated` return is not nullable and the `ensures` already names what it
   holds. From there `free` is the ordinary path, including `free(alloc())`,
   which never names the block at all -- there is no local to look up, but
   there is nothing to look up either, because the call's own temporary is the
   block. What remains admitted is the *callee*: a function whose whole job is
   to allocate cannot prove it returns a non-null block without a null test,
   and there is nothing to return early with until a `_nullable` return type
   exists. Making the grant explicit also made one silence audible --
   `vec_new` returns a pointer to a flexible-array-member struct, whose size is
   not a constant, and that now reads as a dropped contract rather than as
   nothing at all.

   Granting the block put one more admit within reach and then explained why
   it is not: `call_via_returned_ops` calls through the `m` field of a block
   `get_ops` handed back, and with the block tracked the only thing missing is
   permission to call through a *field* whose refinement stated an `is_valid`.
   Wiring that through is a small change and the call then matches -- but the
   witness tuple does not. An indirect call has to supply one hole per ghost
   component of the callee's specification, and a C function-pointer type
   describes parameters, not ghost arity: `m` is declared with two owned
   pointers and two `_plain` ones, while `impl_mixed`'s specification takes
   four witnesses, because its two `_plain` pointers get their values from
   `_ghost_arg`s the type cannot mention. Where the emitter knows which
   function it is calling it reads the arity off the wrapper; where it knows
   only what the contract said, nothing in C says how many. Guessing from the
   declared type is right for every other indirect call in the suite and wrong
   for this one, and a body that fails F\* is worse than an honest `admit()`,
   so this waits on a way to write ghost arity into a function-pointer type
   rather than on translator work.

   `_allocated` is only the commonest way a return type carries ownership, not
   the only one. `func_pointer`'s `itemx_ptr` is a `_plain` typedef with a
   `_refine_value` whose predicate is the author's own `itemx_valid` -- the
   points-to, the `freeable`, and an `is_valid` for the destructor the object
   carries, all in one word -- and that was being left out for exactly the
   reason `_allocated` was. The return type's refinements are now stated where
   the result is, at the exit end only because there is no result before the
   call, with `this` bound to the returned value and a `_refine_value`'s binder
   becoming one more existential in the `ensures`.

   The other end of that is a call that takes ownership away. A `_consumes`
   parameter was refused outright at every call site, on the grounds that the
   caller's bookkeeping did not model the move -- but the move needs nothing
   emitted: the callee's `requires` asks for the ownership and slprop matching
   hands it over. What the caller has to do is *stop* accounting for the
   object, or it would go on believing it could still read it or free it. With
   both halves in place a constructor and a destructor compose the way C
   programmers write them, and `use_mk_itemx` -- make an object, hand it to a
   destructor that dispatches through the object's own function pointer --
   verifies with no ghost step at all.

   An allocation can fail, and a constructor that returns the block has to say
   so. `_nullable` on a return type now puts the entire grant -- the points-to,
   the value binder, the `freeable` -- inside a single `unless_null` conjunct,
   rather than beside a guard as the old model does; `freeable null n` is not
   provable here, so there is nowhere else for it to go. The callee needs no
   step to establish it, both introductions being `pulse_intro`. The caller is
   the harder half: it receives a block that is *typed but unchecked*, which is
   a state the tracking did not have a name for, since an allocation's block is
   untyped-and-unchecked and a handed-over `_allocated` block is
   typed-and-checked. Recording the callee's own words for what the guard
   encloses covers both -- the nullness test spends exactly that slprop and,
   unlike an allocation, has nothing left to claim afterwards. `malloc_return`
   is the acceptance test, and it is the first place where the two models
   genuinely part: PAL's current emitter states the same guard in the callee
   but never spends it at a call site, so a caller under it cannot reach the
   block. The `#ifdef PALOW` there records that rather than working around it.
   A `_nullable` return whose pointee carries refinements still drops its
   contract: the author's clauses would have to move inside the guard, and a
   clause like `mk_point`'s `return->x + return->y == 13` has no meaning when
   the allocation failed. That is a question about what the annotation should
   mean, not a translation gap, and it is left open.

   `_core_ref` can now go. It exists because PAL's ownership of a struct is
   shallow: a `struct a *` says nothing about what a pointer field points at,
   so a back-pointer had to be marked and the ownership behind it spelled out
   in a `_refine` on a separate typedef -- separate because folding it into the
   struct's own predicate would have made two mutually recursive modules.
   Palow's struct ownership already reaches one level through its pointer
   fields, so an ordinary `struct a *` parameter says everything the chain
   `o->pb->y` needs, in the contract and in the body alike, and the annotation
   has nothing left to add. `core_ref_chain` is now two plain functions under
   `#ifdef PALOW`, with the marked-up version kept only for the older model.

   A pointer cycle does not license reordering a by-value member after the
   aggregate that contains it. Merging a forward declaration with its later
   definition can create exactly that order; when the full dependency graph
   has a cycle, ordering now respects the by-value dependencies before breaking
   pointer edges, and breaks a cycle at one of its own nodes, not at an
   unrelated pointer owner waiting for it. The ownership shape of each emitted struct is also recorded,
   rather than recomputed when more types become visible: a recursive
   back-pointer must not retroactively introduce an `_own_spec` that was never
   generated. This keeps the existing boundary at recursive pointers; it does
   not grant ownership of their pointees. `forward_struct` checks reads and
   writes through embedded structs and a union under such a cycle, and
   preserves an outside observer's ownership of the containing object;
   `aggregate_backref_unowned` rejects dereferencing the unowned back-pointer.

   Automatic storage takes the declared type's alignment, including extended
   alignments, rather than trying to derive it from `max_align_t`. The existing
   machine-level `mem_stack_alloc` primitive now takes that alignment; struct,
   union and array wrappers pass it through. Heap allocation is unchanged:
   ordinary `malloc` still guarantees only `max_align_t`. `aggregate_alignment`
   checks over-aligned locals and arrays; `overaligned_heap` rejects obtaining
   the same alignment from an ordinary heap allocation.

   A custom raw allocator's alignment comes from its own contract, not an
   implicit `max_align_t` promise. Claiming its bytes now exposes the existing
   address-divisibility definition and proves the target type's alignment
   directly. `xmalloc_generic` includes an eight-byte-aligned allocator used
   for a four-byte-aligned scalar; `custom_allocator_alignment_bad` rejects
   claiming a sixteen-byte-aligned object from that weaker guarantee.

   The other half is about not over-claiming. A contract that splices ownership
   in, in the author's own Pulse, may have granted anything at all: the emitter
   does not read those words and so cannot say what is *not* owned. It used to
   say it anyway for a dereference it could not account for, and refused the
   body. It now steps aside and lets slprop matching decide, which is where the
   honesty is -- if the splice did not grant the access, F\* rejects it and the
   body never gets written. The same rule already applied to a spliced
   `_requires`; what was missing is that a type-level `_refine` is exactly as
   opaque, which is what `refine_struct`'s `_plain` struct with a hand-written
   points-to is.

   One thing that looked like the next step turned out not to be. A
   `_refine_value` whose body is word for word the generated points-to, as
   `inline_array_aliasing` writes it, could be recognised as naming the
   pointee, which would let its contracts read fields through the pointer. It
   does -- but the bodies that then become translatable hand a decayed inline
   array to a callee, and that needs the field focused out of the struct's
   points-to, which puts the struct's record at a new value while its deep
   ownership is still stated at the old one. `struct_S_own` is keyed on the
   whole record, so the two no longer match. Fixing that means keying the deep
   ownership on the fields it actually reaches, which is a change to the model
   rather than to the translator, and it is left for one.

   A `_nullable` return says the allocation may have failed, and everything
   the contract promises about the object then holds only when there is one.
   Palow now states it that way: once the author's own `_ensures` have been
   translated, every clause and every existential that speaks of the returned
   block moves *inside* the nullness guard, beside the ownership it is about.
   Stating it outside would be a promise the callee cannot keep on the failing
   path, which is exactly what PAL's emitter does, so the nullable spelling of
   `mk_point` is Palow's alone. The same guard is no longer tied to
   `_allocated`: a constructor that hands back a validated object through a
   `_refine_value` -- `func_pointer`'s `mk_itemx` -- gets it too, because
   `_nullable` means the same thing whatever put the ownership there.

   Two things fell out of finally running those bodies rather than admitting
   them. `ghost_fnptr`'s `get_ops` returns a table whose `m` field carries a
   weakened contract, and the body was putting that validity down on the way
   out: a validity the postcondition names is one the caller receives, so the
   release pass now reads the assembled `ensures` and leaves those alone. And
   its hand-written `m_wpost` needed `prevent_lifting`, for the same reason the
   old model's copy does -- without it Pulse unfolds `post_of`, hoists the
   existential out of the precondition, and the coercion no longer has the type
   `weaken` wants. `func_pointer`'s `mk_itemx` fills a `malloc`ed object one
   field at a time, and a field focus splits a points-to that uninitialised
   storage does not have; that now says so instead of focusing something that
   is not there.

   Two facts that were in the contract all along but that nothing could read.
   A `_pure` array global is published as a sequence constant rather than as an
   object, so `my_array._length` has no ownership record to come from -- but it
   does not need one: the constant's own refined type fixes the length, and
   reading it there is all `global_array_tactic`'s precondition wanted. And
   "the body has a `_requires` to lean on" was being asked as "did the author
   write a `_requires`", which is not the same question: `refine_always`'s
   length fact arrives from a `_refine` on the parameter's type and lands in
   the emitted precondition like any other, so the body may use it. Both are
   now read off what the precondition actually says.

   The constant table came with a proof attached, and it is the more
   interesting half. `global_array_tactic` proves its thousand-element array
   sorted with a tactic, over the list the initialiser gave, and then carries
   the result to the indexed form. In PAL's model that crossing is
   `array_spec_to_list`; in Palow it is `ConstSeq`'s indexing lemma, which is
   an SMT pattern, so the whole bridge is one `()`-proof and the tactic itself
   is unchanged. The fact is the same and only the module it lives in differs,
   which is what a `const_seq` was meant to buy.

   A freshly allocated block is filled in the same way a local struct is.
   Scatter/gather already existed for stack variables: a struct whose fields
   are written one at a time is taken apart into per-field uninitialised
   storage, each field is written on its own, and the pieces are put back
   together as a whole value at the last write. `malloc`ed storage wants
   exactly the same treatment -- the only difference was that the mechanism
   was keyed on a slot -- so the target is now either a slot or a block, and
   `mk_itemx` builds its two-field object in place instead of admitting.

   That exposed a bookkeeping question about who owns a returned validity.
   On the way out of a function, the emitter puts down every `is_valid` it
   seeded for a function pointer, unless the postcondition hands it to the
   caller -- which it recognises by reading the assembled `ensures` text for
   the wrapper's name. When the return's ownership is the author's own Pulse,
   as `Itemx_spec.itemx_valid` is, there is no name to find: the validity is
   inside a definition the emitter cannot see through. A spliced return
   therefore keeps what it was given, rather than dropping a validity the
   caller's `_ensures` promises.

   Handing over a piece of an object. `&a[i]` and `&p->f` are addresses the
   emitter could already compute, but handing one to a callee is handing over
   the storage behind it, and nothing said which storage that was. It is the
   same focus a subscript or a field access opens, held for the length of the
   statement instead of for the length of one read -- so an argument that
   names a place now opens it, hands the address over, and closes it after the
   call returns. An `_out` parameter wants the write-only view, and a place
   that already holds a value gives that value up on the way in, which is the
   step a written local was already taking. `array_to_ref` writes through an
   array cell and through an `_out` cell without a ghost step of its own,
   where PAL needs four.

   Reading something that is not in memory. A structure passed by value is an
   F\* record and a fixed array inside one is a sequence, so `s.c` and
   `s.b[i]` are projections: no address, no focus, and nothing to give back.
   The emitter was reaching for storage anyway, and refusing when the
   structure had none it could name -- which is how a plain scalar field of a
   by-value parameter came to be admitted. The same holds one step further
   out: a constant table reached through a field of an immutable global is a
   closed term, and indexing it is `Seq.index` of that term rather than a
   read. `const_seq_with_len` is what keeps the second one affordable, since
   its length and its indexing are the SMT patterns the solver needs and the
   list is never walked.

   Two ways of getting storage at the right moment. A parameter is passed by
   value, so it only acquires storage when the body takes its address -- and
   the emitter was allocating it at the `&`, which is too late if the `&` is
   inside an `if`: the arm would release storage the code after the `if` still
   reads through. The object exists for the whole call whatever the source
   happens to look like, so the allocation moves to entry for any parameter
   the body addresses anywhere, and `issue39`'s last case stops being a
   refusal. In the other direction, a variable-length array is the same object
   a fixed-size local array is -- `n` elements of storage written one at a
   time -- and the model's `array_stack_alloc` already takes a value for `n`.
   What C does not give is any guarantee that `n` of them fit in a `size_t`,
   so the byte count is a real obligation, discharged by the function's own
   `_requires` exactly as an array allocation's is.

   An `_out` array is storage the callee is handed and a value it gives
   back. Both halves are the same bytes and the same length; what changes is
   what is known about the cells, so the contract asks for the `option` view
   going in and promises the plain one coming out, with a `pure` clause
   tying the two lengths together. Keeping the incoming sequence as an
   ordinary binder rather than hiding it behind `array_pts_to_uninit` is what
   lets `a._length` in a precondition go on meaning `Seq.length` of it, which
   is the only thing a caller can say about storage whose contents are
   indeterminate. The obligation that the promise is kept is `array_somes`,
   emitted on the way out: it asks that every cell was written, which is the
   honest reading of C's rule against handing back an object that is partly
   indeterminate. It is discharged, and not assumed -- a function that leaves
   a cell alone fails, as it should.

   Getting an array *to* such a parameter is three cases and they are all
   cheap. A local array is already held in the `option` view, so handing it
   over costs nothing going in and one `array_unsomes` coming back, because
   the slot has to be released in the view it was allocated with. An array
   parameter this function holds a value for gives that value up with a
   single `array_unsomes` and needs nothing afterwards, since what the callee
   returns is the plain view it was already holding. And an `_out` array
   passed straight on needs neither: dropping it from the list of unwritten
   parameters is also what records that the callee filled it, so the exit has
   nothing left to prove about it.

   The array behind a *pointer field* turned out not to be the wall it
   looked like. Deep ownership is one slprop about the whole record, but it
   is a `let`, and the generated `_own_scatter` and `_own_gather` already
   take it apart into one points-to per field and put it back -- which is
   how a dereference through such a field has always worked. Handing the
   field's array to a callee is the same borrow, held for the length of the
   statement and given back by the same gather. Where the field is not one
   the contract owns deeply there is nothing to unfold, and the call is
   refused by name rather than left to F\* to fail on a points-to that was
   never granted.

   The `_out` work made those call sites reachable for the first time, which
   is also how it surfaced a stale corner: a `return` is not routed through
   the statement path, so a borrow taken by the returned expression was never
   given back before the frame was released. Nothing had reached it before,
   because every function that could was admitted for an earlier reason.
   That is the recurring shape of this port -- each gap closed exposes the
   next one, and the count is only honest because every one of them is
   written into the generated file.

   Two smaller gaps close on the same observation from opposite ends. A
   `_refine_always` clause is one the caller may rely on before it has written
   anything -- it is a fact about the storage, not about a value living in it
   -- so it belongs in the uninitialised view of an `_out` array, where until
   now nothing at all was stated. The old reasoning asked whether the
   parameter had a precondition to hang the refinement on, which an `_out`
   parameter by construction does not, and so silently dropped the one kind of
   clause that does not need one. Stating it against the `option`-valued view
   makes an `_out unsigned arr[4]` carry its own length inward, which is what
   a body needs before it may subscript it.

   A `void *` closes the same gap from the other side: it is an address about
   which nothing is known, which is exactly what this model's `ptr` already
   is. The old emitter had to reach for a `core_ref` and convert it before a
   points-to could even be spelled, and Palow's translator had inherited the
   habit of asking what a pointer's target looks like before it would accept
   the parameter at all. Asking that question of `void` has no answer, so it
   refused. Treating a `void *` as a pointer that simply owns nothing -- the
   same treatment `_plain` already gets -- is both less code and more honest,
   and it is the first place where erasing the pointer-kind distinction pays
   for itself in the surface language rather than in the emitter.

   A multidimensional array field is where the byte-level view stops being a
   reformulation and starts being a simplification. C lays `int arr[3][4]` out
   as twelve consecutive `int`s with nothing between the rows, so at byte
   level there is no such thing as a row: there is one flat run of storage,
   and `arr[i][j]` names element `i * 4 + j` of it. The old model gives the
   outer subscript an array handle of its own and then has to explain what the
   inner subscript does to it -- which it does not manage for a write, where
   the element turns out to be a `full_array_lspec` rather than an array. The
   flat view has no intermediate object to get wrong. It costs one
   restriction, which is that the row has to be a constant: the flat index is
   an addition, and an addition of two `size_t`s carries a `fits` obligation
   that neither the body nor the contract is in a position to discharge, so a
   variable row is refused by name rather than emitted and hoped for.

   The same flattening settles the initialiser. `grid g = {{{1, 2}}}` has
   nesting that says where a row ends and C11 6.7.9p21 says what fills the
   rest of it; once the target is one sequence of twelve, both rules are read
   off in a single pass and what comes out is the twelve-element literal the
   field's type asks for, rather than a three-element sequence of
   four-element sequences that no longer has anywhere to go.

   A union arm of array type is not a corner case but the whole point of
   giving unions a byte-level representation: `union { uint8_t bytes[4];
   uint32_t word; }` is the type-punning idiom, and the array arm is the side
   of it that looks at the bytes. It was skipped only because every arm was
   spelled with a single `_repr` name, which an array does not have -- its
   ownership is the array combinator applied to its element's. Giving a union
   arm the same shape a struct field already has makes the whole arm-by-arm
   machinery go through unchanged: the case split in the representation, the
   focus and unfocus pair, the step that makes an arm live, and the
   element-by-element fill that a whole-union write needs. What the model says
   about such a union is then exactly the interesting thing -- that the four
   bytes and the `uint32_t` are the same storage, and that nothing in memory
   records which of the two it currently is.

   Subscripting a live arm follows from the same shape, and needs nothing
   new: focusing a live arm hands back the whole sequence, so `a->bytes[i]` is
   reached exactly as an element of an array field of a struct is. Activating
   a *dead* arm is the case that stays out, because the storage it yields
   remains storage until every element has been written, and that is a fact
   which would have to be carried from one statement to the next.

   A bit-field is not an object, and that is the whole of what the model has
   to say about one. It has no address, no size and no storage of its own:
   what it has is a position inside the storage unit it shares with its
   neighbours. So a bit-field gets no points-to. The *unit* is an ordinary
   unsigned integer object with an ordinary byte representation, and the
   bit-field is a function of its value -- the `w` bits at offset `o`,
   `(u / 2^o) % 2^w`. The struct's record accordingly holds one field per
   unit and none per bit-field, and a member access is not a projection but
   an application of that function. Everything the byte-level view already
   does -- the representation, the padding, the focus and unfocus pair, the
   scatter and gather into storage -- then goes through with no idea that
   bit-fields were involved, because by the time it looks there is only an
   unsigned integer field at a byte offset.

   Which bytes the unit covers is not something C says; the ABI says it, and
   clang has already decided, so the frontend now reports a bit-field's *bit*
   offset instead of skipping it, and the emitter reconstructs the unit as
   the byte range from the first bit-field of a run to the start of whatever
   comes next, narrowed to a width an unsigned object can have. `unsigned a:3;
   unsigned b:5; unsigned full;` comes out as `{ fld_bits0: UInt32.t;
   fld_full: UInt32.t }` with the unit at offset 0 and `full` at 4 -- the
   three bytes the two bit-fields do not reach are part of the unit, which is
   the only thing that can own them.

   Reads and writes are then what a C compiler emits. A read is a read of the
   unit and an extraction; a write is a read of the unit, a substitution and
   a write back, because the neighbours have to survive the store. The
   masking C does on a narrowing store is the model's -- `put` takes `x % 2^w`
   -- so `s->a = v` on a three-bit field provably leaves `v % 8` there, which
   is what the test's `_ensures` says. The supporting arithmetic is one small
   module, `Pulse.Lib.C.Palow.Bits`, with no slprop in it at all: `get`,
   `put`, that a `put` is read back, that a unit stays inside its width, and
   that writing one field leaves the others alone. The bits of a unit that
   belong to no bit-field are carried along in its value, untouched and
   unconstrained -- which is exactly what C says about them, and is a thing
   the field-wise model could not have expressed.

   A flexible array member is the last field shape a C struct has, and the
   only one whose size is not in its type. Palow gives it the shape its
   meaning demands: the field's value *is* the sequence of elements, so
   `struct vec { unsigned len; int data[]; }` becomes `{ fld_len: UInt32.t;
   fld_data: Seq.seq Int32.t }` and the points-to holds `array_pts_to` over
   however many cells the value says. The struct contributes no fixed bytes
   for the member, which keeps `sizeof` and the padding computation exactly
   what the C ABI says, and it has no automatic-storage view at all -- a
   flexible array member cannot live on the stack, and the model now says so
   by construction rather than by refusing the struct.

   That much would still be useless without the invariant. The whole idiom is
   that some *other* field says how long the array is, and in PAL that is
   written `_refines(this._length == len)` on the member. Such a clause names
   a sibling field with no qualification, which nothing in the translation
   had ever had to do: a field refinement bound `this` and nothing else, so
   `len` was a free variable and the clause was dropped for want of a type.
   Field refinements now carry the struct they were written on, and the
   sibling fields are put in scope -- as terms projected out of the same
   struct value, and as types, so that the clause can be elaborated at all.
   With that, `vec_get` and `vec_set` state `Seq.length data == len` at both
   ends of their contracts and prove their own bounds from it, with no
   annotation in the C source beyond the one a reader would write anyway.
   What remains admitted is the *allocation* -- `calloc(1, sizeof(struct vec)
   + n * sizeof(int))` needs a sized allocation in the model, which is a
   separate piece of work.

   Floating point was the last C scalar Palow could not store. F* already
   has IEEE-754 arithmetic on `Float32.t` and `Float64.t` -- addition,
   comparison, literals -- and that was never the problem; what F* does not
   say is what a `double` *looks like*, and a byte-level memory model cannot
   do without that. `float_pair.d` sits eight bytes into its struct with four
   bytes of padding before it, and those eight bytes are an object like any
   other. So Palow adds exactly one thing per width: an injective map from a
   value to the `w`-bit pattern that represents it. Injectivity is the whole
   assumption, and it is the right one -- C keeps distinct object
   representations distinct, which is precisely the case of `+0.0` against
   `-0.0`, or one NaN payload against another. The converse is *not* assumed:
   nothing says every bit pattern is a value, because C allows trap
   representations and no part of Palow needs it.

   With that in place a float is an ordinary scalar. The points-to, the
   `_repr`, the eight resource lemmas, reads and writes, arrays of floats and
   floats as struct fields are the same construction every other scalar gets,
   with `float32_bits` sitting where a signed integer has `Encoding.to_bits`
   -- the two blocks were generated from the `int32_t` and `int64_t` ones by
   substitution, which is the clearest evidence that nothing about floating
   point is special *to the memory model*. The translator side is the
   arithmetic: literals go to `of_literal`, the operators to F\*'s, and the
   conversions say what C says -- widening `float` to `double` is exact and
   narrowing rounds, so they are two functions and only one is invertible,
   where a model without them would have to route the conversion through an
   integer and get a different answer. `==` is `ieee_eq` and not F\*
   equality, since C's `==` identifies the two zeros and makes a NaN unequal
   to itself. The whole of `test/float_double` -- four functions and a struct
   with padding between a `float` and a `double` -- now translates with no
   skip, no dropped contract and no admit.

   A `_refine` written on a struct *field* is an invariant of the struct
   type, not of any one function's arguments, so stating it in a contract was
   always the wrong place: it reached parameters and nothing else, and a
   value that arrived as a return, a local or a global did not have it. It
   now goes on the field's type in the generated record --
   `fld_n: (v: Int32.t { 0 < Int32.v v /\ Int32.v v < 100 })` -- where
   nothing can construct a value of the struct without it, and every ghost
   binder that builds such a record (`unfocus_n`'s `#y`, `gather`'s `#val_n`)
   is widened to match. A refinement about an `_array` field is about the
   extent behind the pointer rather than about the address, so it goes on the
   ownership record's field instead, which is the same idea one level down.
   The one visible consequence is that `{sn}_repr_zero` disappears for such a
   struct: a zeroed `struct box` is not a `struct box`, so there is no lemma
   to state, and the `calloc` that wanted one has to fail. That is the
   invariant working, not a gap. Two kinds stay dropped and say so: a
   `_refine((_slprop) ...)`, which is not a property of the value at all, and
   a clause naming a *sibling* field, which is sayable in the record type but
   would also put a proof obligation on every write to the sibling. Dropped
   contracts fall from 31 to 23.

   With enough of the port in place to mean something, the suite was measured
   against the current model on equal terms for the first time -- same
   machine, same parallelism, same one-module-per-declaration packaging on
   both sides. Palow uses 2.75x less CPU and is about twice as fast per test,
   except on wide structs, where it is several times slower and the cost grows
   quadratically with the field count. Chasing that found a pure emission-order
   bug worth 42% of a wide struct's verification time, and a second quadratic
   that is a real design question. The numbers, the experiment that isolates
   them and the annotation-overhead count are under "Evaluating the cost".

   `packet_space_connection` -- MsQuic's packet-space/connection back-pointer
   dance, the largest real-code example in the suite -- was then ported in
   full: three functions, zero admits, zero dropped contracts, verifying under
   both memory models from one C file. It had been marked as model-specific,
   which was wrong: it *uses* `_core_ref`, it does not test it, and real code
   is exactly what the new model has to carry. Two encodings vanish. A
   back-pointer field holds a `ptr` rather than a `core_ref`, so
   `struct_connection_pts_to (conn_of ps_v)` is directly sayable and the
   `core_to_ref` conversions go; and a fixed array field is a length-refined
   `Seq.seq`, so a slot is `Seq.index` and an install is `Seq.upd` instead of
   an `option` under a mask. The helper module shrinks by a fifth.

   Nothing in the C had to name a model predicate to get there. A test may now
   ship two copies of the same hand-written module under the same module name,
   one per model, and the include path chooses. (The copies were
   `helpers/` and `helpers_palow/` at the time; since milestone 10 they are
   `helpers_old/` and `helpers/`.) Annotation churn in the C is one of the
   things being measured, so it should not be inflated by a module name.

   Three translator changes came out of the port. A `requires` clause is now
   emitted one per line rather than joined with `**`, because a spliced clause
   may be a top-level `exists*`, which does not parse to the right of a `**`.
   A single-object `_out` parameter is registered as an uninitialised slot for
   the pointee address `var_p`, so the field writes through `p->f` scatter into
   the caller's storage and gather at the end exactly as they do for a local --
   including nested struct fields and reads of fields already written. The
   address rule that normally rejects dereferencing an ungranted pointer first
   checks for that `*p` slot; scalar `_out` parameters and `_out` arrays keep
   their existing paths. This deletes the last two ghost statements from
   `PalPacketSpaceInitialize`. And such a parameter no longer promises its
   points-to back when the author's `_ensures` states ownership itself: the
   mode constrains what arrives, the contract says what leaves, and promising
   the object twice is promising it once too often.

   The second real-code example, `intrusive_list`, went the same way. The
   first surprise was that removing its backlog marker did not add work but
   removed it: the marker sets `splice_inline = false` and clears the opaque
   types, and *that* was what produced all 26 of the suite's remaining
   skips. Unmarked, the generated code has four admits and no dropped
   contracts, and the whole job was making 6100 lines of hand-written theory
   verify against the new model. That theory touches memory in very few
   places, so it was enough to write two shims -- `IntrusiveListNodeRef`,
   which presents Palow's node in the shape of `Pulse.Lib.Reference`, and
   `IntrusiveListItemRefs`, which does the same for the three client structs
   -- and to change a `module R = ...` line in each of the eleven helpers.

   Two things had to become explicit that the old model assumed. Recovering an
   item from its embedded link is arithmetic in Palow rather than an axiom, so
   `(a -? n) +! n == a` holds only when `n <= addr_of a`; stating that as a
   `pure` conjunct of each payload predicate is no loss, because it says
   exactly "this address is a link field inside an item". And a local struct
   is freed as *storage*, so a list's head gives up its value when the list is
   released, where the old model can free a local that still holds one.

   The larger difference is that most of the theory's open/close pairs turned
   into nothing. The old model has to open a struct into one reference per
   field before it can touch a field at all; Palow addresses a field as the
   object's address plus an offset and writes the `focus`/`unfocus` pair
   around each access itself. So `$unfold` and `$fold` join the list of
   ghost statements the emitter replaces, and several helpers became
   identities that survive only because the C names them. `$unfold-uninit` is
   the one member of the pair that still says something: that the object is
   storage the function owns whose contents are not yet valid, which is the
   uninitialised slot an `_out` parameter already gets.

   The last translator change was a joining bug rather than a memory one.
   Pulse joins an `if` by matching on the condition and can only reduce that
   match inside an arm when the condition is a name -- so two `if`s on the
   same call, which is what `assert` inside `if (assert_enabled)` compiles to,
   produced a join the outer one could not prove. Binding the call first costs
   nothing, because C evaluates the condition once anyway.

   The C itself needed no model-specific spelling: where it named a model's
   own predicate it now names a helper that each `helpers` tree defines for
   itself. Both models verify from one source.

   Three more of the backlogged tests came off the list together, because
   they turned out to be three views of one question: what does a *name for a
   place* mean when the place is bytes?

   `union_test3` writes a union arm field by field, which C says activates the
   arm. Palow's generated union module already had the step -- `switch_uninit_m`
   gives up the union's value for the arm's uninitialised storage -- so the
   translator only had to recognise `$activate` and then notice that an arm
   lives at the union's own address, which makes it plain storage that the
   field-scatter machinery can fill. The last field write gathers the arm and
   `unfocus`es it back into the union.

   `arrayptr_ref` writes two fields of an array element, and there is no point
   between the two writes at which the element is a value -- so the
   per-statement focus/unfocus bracket cannot work. The author's
   `$unfold-uninit` ... `$fold` pair *is* the bracket, and the emitter now
   keeps the element focus standing across the statements between them.

   `fnptr_spec` needed no translator change at all: its one model-specific
   line was `Pulse.Lib.Reference.pts_to` on a `_plain` pointer, which each
   `helpers` tree now defines for itself under one name.

   Pointer arithmetic that names an element -- `int *p = a + 3` -- is now an
   alias for `a[3]`, which is what lets `*p = 42` stand without the contract
   having to grant `p` separately. The distinction that took a second attempt
   to get right is that an alias used *as a pointer value* -- compared,
   subtracted, offset again -- needs no ownership at all, so the focus that
   spells its address is computed and then withdrawn again; an alias *passed
   to a callee* still hands the focus out.

   With `arrayptrs`, `dpe` and `antiquot` the backlog of tests still written
   against the old model's predicates is **empty**. Only `core_ref_struct`
   stays marked, and it stays marked because `_core_ref` is a thing Palow
   deliberately does not have.

   `arrayptrs` is the sharpest illustration of what the model buys. The old
   model carries an array pointer's parent in a separate `arrayptr_pts_to`
   claim, threaded through every loop invariant, because an array pointer
   there is an index into a value and the value has to be found again. A Palow
   pointer already *is* an address plus a provenance tag, so the claim is `emp`
   and the offsets the old model reads off an `arrayptr` are arithmetic on the
   address. Both models now read from one source: the four places where they
   genuinely differ are behind names -- `off`, `span`, `claim`, `found` -- that
   each `_include_pulse` block defines for itself.

   `dpe` needed the same treatment one level up. Its ghost state records the
   *contents* of the UDS and CDI buffers, which the old model reads off the
   array object with `array_value_of`. A Palow array pointer has no value to
   read, so the value is a binder in the contract and the parameter is
   `_plain`: ownership spelled by hand is exactly the escape hatch for a
   contract that needs to name the sequence. Everything else in `dpe` --
   `uds_pred`, `cdi_pred`, the `context_full_data` tags -- is a one-line
   translation, because `array_pts_to` over the byte representation *is* what
   the old model's `full_array_spec` was standing in for.

   `antiquot` turned out not to be model-specific after all. Only one of its
   assertions named a model -- `|->`, which is a typeclass the old model has
   on `ref` and Palow does not have on `ptr`, since every C type publishes its
   own points-to. Spelling that one line twice took the test from four
   `admit()`s and a dropped contract to one.

   And then the floor went too. `core_ref_struct` was the last marked test,
   kept because it is *about* `_core_ref` -- a mutually recursive pair of
   structs where the back-pointer has to be marked so that the two F\* modules
   do not refer to each other. In Palow there is nothing to break: a pointer
   field's F\* type is `ptr` whatever it points at, so the two type
   declarations are already acyclic. What survives is the *ownership* cycle,
   parent owning child owning parent, and that is a fact about the C rather
   than about the model -- the back-pointer is non-owning, which is what
   `_plain` says and what `_core_ref` was standing in for. The one translator
   change is that a `_plain` pointer field no longer forces the struct it
   points at to be emitted first, because in Palow the only reason for that
   order is the ownership predicate, and a `_plain` pointer has none. Without
   it the emitter broke the cycle by dropping one side's ownership *silently*,
   which is the one thing this development is not allowed to do.

   So **no test carries a marker any more**: every one of the 60 tests is
   translated in both memory models from a single C source, and every
   remaining weakness is a counted `admit()` or a counted dropped contract.

   The five dropped contracts left in `dpe` turned out to be one question
   asked five times: **a refinement is not required to be all ownership or all
   proposition.** `context_obj`'s `_refine_value` says
   `tag_relation(*this, state) && context_full_pred(*this, state)` -- the tag
   agrees with the ghost state, *and* here is the ghost state -- and C has one
   conjunction to write both with. The emitter used to decide which of the two
   a clause was by looking at the whole clause, so a conjunction of the two was
   neither and was dropped. It now splits the clause on `&&`, reads each
   conjunct as whichever it is, and puts the result back together the way Pulse
   writes it: the ownership side by side, the propositions gathered under one
   `pure`. An `_slprop`-valued `_let` counts as ownership, which is what lets
   the author name a predicate once and use it in several contracts.

   Two smaller things fell out of the same clause. A refinement written on a
   *return* type bound `this` by value, so `*this` had nowhere to go; it now
   keeps the pointee entry the `ensures` grants and only overrides the
   *spelling* of `this`, which is the result binder rather than `var_return`.
   And the ghost value a return's `_refine_value` quantifies over is now what a
   `_letimpure` accessor applied to the result denotes, so `init_engine_context`
   can say what state the context it returns is in.

   `dpe`'s own source needed four contracts rewritten for Palow, all for the
   same reason: they named the value of an array with the old model's
   `array_value_of`, and a Palow array pointer is just an address. They use the
   `_plain` idiom `compare` already used -- the ownership spelled by hand, the
   value a binder -- and the state of a context through the `_letimpure`
   accessor rather than through `DPE_predicates`, which is hand-written Pulse
   this model does not translate. `dpe` now verifies in both models with **no
   dropped contracts at all**.

   Two of the remaining drops turned out to be the census being wrong rather
   than the translation being weak, which is its own kind of failure. A
   `_letimpure` accessor was only readable when some `_refine_value` already
   quantified over its value; but an accessor has a *definition*, and
   `_letimpure` exists because the value cannot be **computed**, not because it
   cannot be **named**. Where that definition is something a contract can say
   -- `letimpure`'s `first_byte(h)` is `h[0]`, which is `Seq.index` of the
   sequence the contract already owns -- the actual argument is substituted
   into it and the clause is read directly. The substitution covers only the
   forms a specification is written in and gives up on anything else, spliced
   Pulse above all: inlining a definition the emitter does not fully
   understand would be exactly the silent weakening this is built to avoid.

   And an *ownership* `_refine` written on a struct field was reported as a
   dropped contract because it could not go on the field's type in the
   generated record. It never could have: an F\* type cannot hold an slprop.
   The contract states it instead, at every position a contract has -- a
   parameter that is such a struct, a parameter that points at one, and a
   result -- which is the same place the old model puts it, in the struct
   predicate rather than in the struct type. Nothing was lost, so nothing is
   reported. What is still reported is the case that *is* lost: a clause naming
   a sibling field, which the record could carry but which would put an
   obligation on every write to the sibling.

   The two remaining guarded cases fell to the observation that `unless_null`
   distributes over `**`. A `_nullable` parameter's refinements used to be
   dropped wholesale, because the generated grant is one
   `unless_null p (pts_to ** clause)` and a refinement arrives as a separate
   clause with nowhere to put the guard. But
   `unless_null p (a ** b) == unless_null p a ** unless_null p b`, so a guarded
   refinement is just an ordinary ownership conjunct with the guard wrapped
   back around it -- the same slprop the old model states, reached from the
   other direction. A value refinement behind a guard is still refused, and now
   says why.

   `inline_array_aliasing` was the last one, and it was the *test* that was
   wrong rather than the translator. The struct has a pointer field that is
   deliberately aimed at the struct's own inline buffer; the generated deep
   predicate would then claim that buffer twice, once through the struct's
   points-to and once through the pointer, which is unprovable and rightly so.
   Marking the field `_plain` says what the C means -- this is a bare address,
   not an owned extent -- and the contract can then be stated in the ordinary
   way. Saying it needed two small pieces: a contract can now take the address
   of a place, so `&s->inline_buf[0]` is `s +! offsetof_inline_buf`, with a
   member folding into an offset and a constant subscript into an element
   stride; and passing an inline array field to a callee now opens the field
   focus for the statement and gives it back with the matching unfocus, since
   what such a callee needs is not a separate ownership to unfold but a view of
   part of this object.

   `dpe`'s hand-written ghost helpers were the next thing to fall, and the
   reason they had not translated was smaller than it looked: an antiquotation
   inside an `_include_pulse` block could name a `$declare`d binder and a field
   of one, but not a `_let`. A `_let` is an ordinary F\* definition, so there
   is no reason a hand-written fragment should not name it -- and every reason
   it should, since the whole point of the helpers is to manipulate the same
   predicate the contracts are written in. Two further pieces went with it: an
   include block is now emitted *after* the `_let`s rather than before, because
   nothing in a `_let` can name an include block's definitions except
   textually; and a fragment nested inside an antiquotation is spliced in the
   enclosing fragment's scope, which is what
   `$(context_full_pred(s, _inline_pulse(PL_Engine uds)))` needs.
   `DPE_predicates`, previously dropped whole, now translates and verifies.

   A ghost statement wants the *value* of an object, and a load is only one way
   to get one -- the expensive way, which needs the object's type to have a
   whole-value read at all. The ownership in hand already determines the value,
   so where a load is impossible the witness of the points-to is named instead:
   `with x. assert (S_pts_to a p x)` costs nothing and works for an object
   whose type has no read, which is exactly the case a ghost statement about a
   tagged union runs into. That is `antiquot/test_union`'s body, and it is what
   lets `dpe`'s `elim_context_full_pred_uds` be applied at all.

   That left `dpe`'s bodies failing for three later reasons -- reading the live
   union member, freeing a block whose `freeable` came from a ghost helper, and
   handing a callee an array reached through a union member -- and all three
   turned out to be one thing. The emitter's refusals assume it is the only
   source of ownership, and a contract that splices ownership in can have
   granted anything, in words the emitter does not read. `spliced_own` already
   said exactly that and was already trusted by dereferences; it is now trusted
   by a call argument, by a union tag and by `free` as well. The honesty is
   unchanged: the emitter says nothing and slprop matching decides, so if the
   splice did not in fact grant it, F\* rejects the access. `spliced_own` was
   also not being set by the path that actually carries `dpe`'s ownership -- a
   `_refine_value` whose clause is ownership -- which is why the trust had
   nowhere to apply.

   Freeing needed one library step. Giving storage up is the one operation
   whose length the caller usually does not have to hand: the ownership being
   given up says how long the extent is, and the `freeable` beside it says how
   much storage goes back. `array_forget_full` asks the ownership rather than
   the caller, which is what a `free` of a pointer read out of a union member
   needs, there being no allocation site nearby to have remembered a length.
   Two of `dpe`'s three admits go, and `destroy_uds_context` and
   `mk_l0_context` now verify with real bodies.

   What was left in `dpe` was the C rather than the model. Palow treats
   allocation as fallible and says so, and `derive_child_from_context` never
   checked what `calloc` returned. Checking it is a one-line C fix and costs
   the contract nothing -- the context is untouched when allocation fails,
   which is exactly what the `!return` postcondition already promised. It did
   need one thing of the model: a `calloc`ed extent lands in the uninitialised
   view, every cell a `Some` but a `Some` all the same, and a callee that takes
   an ordinary array wants the other view. The claim across is exact, since
   the values are the zeros the allocator promised, and which view a block is
   in now decides how `free` gives it back.

   The two `dpe` admits that remain are the same story one step further on:
   `init_engine_context` and `init_l0_context` hand a `malloc` nobody checked
   to an `_out` parameter. Fixing that means letting those functions fail,
   which is a change to their signatures rather than to their bodies.

   `c_assert/checked_add` was refusing a body that contains no subscript at
   all, and the reason turned out to be a rule that is right about pointers
   and silent about anything else. A local assigned once from `a + i` is a
   name for the element `a[i]`: that is how C spells an interior pointer, and
   recognising it is what lets an access through the local take the same path
   a direct subscript does. But the rule was stated on the shape of the
   expression alone, so `int result = a + b;` -- two integers, a sum -- was
   read as a name for `a[b]`, and the next mention of `result` went looking
   for an array parameter called `a`. Addition is only pointer arithmetic when
   something is a pointer, so the rule now asks; where the type is genuinely
   unavailable it leaves the alias alone, since the question is asked to
   reject a sum of integers and not to second-guess the rest.

   A union's *array* arm can now be `$activate`d. The model already had the
   step -- `switch` hands back the arm's storage as an array of `option`s, and
   `union_array_member` was written to check exactly that -- but the emitter
   only knew how to record a scalar arm, because an array arm has no single
   Palow name: its ownership is the array combinator applied to its element's.
   An activated array arm is now the same kind of slot a local array is, and
   the element writes go down the path they already went down. What is new is
   knowing when it is over: an arm is storage until every one of its elements
   holds a value, so the indices written are counted, and the write that fills
   the last one is the one that hands the arm back to the union -- the same
   step a struct arm's last *field* write takes, counted by index instead of
   by name. That last step needs to name the arm's value, and nothing does:
   the elements were written one statement at a time. `array_claim_all_somes`
   is the model's answer -- a sequence all of whose cells are `Some` is a
   sequence of values, and which values it is need never be said.

   A `return` from inside a loop is no longer a blocker, and the reason is
   embarrassing: Pulse has a `return`, and it works in a `while` body. The
   emitter had assumed otherwise and rejected four functions on that ground.
   What an early return has to do is what falling off the end does -- flush
   whatever is pending, close what the frame opened, give back every local it
   allocated -- and then say `return v;`; whether what is left implies the
   postcondition is the loop invariant's business, not the emitter's. The one
   thing the C had to supply is a length: the old model's array ownership
   carries `Seq.length`, Palow's does not, so a loop that subscripts an array
   parameter needs `_invariant(a._length == len)` spelled out. That is an
   unconditional addition both models accept, not a divergence.

   `ptrdiff_t` is `int64_t` on the target Palow fixes, so it converts like
   one; a difference that came out negative and is added back to an address
   still lands in the right place, because `( +! )` is modular.

   The two intrusive-list `find`s were the interesting case, and they were
   failing for a reason the admits had been hiding. A payload predicate hands
   the client the item minus its link, and the list owns the link; Palow reads
   `item->value` from the item *as a whole*, so opening the payload has to
   join the two back up. Both example shims now do that. But then `node->next`
   -- read through the pointer to the link, while the item is whole -- had
   nothing to read: the link is inside the item. The C says where the
   ownership is, just not in that expression: `_container_of(node, struct
   item, link)` is the body announcing that `node` is not an object of its own
   but a member of one. From that point on an access through `node` opens the
   container first, which is the same nested-field focus `item->link.next`
   would have taken. Two spellings of one place, and only one of them says
   what is owned.

   The two intrusive-list `find`s took three more corrections, and each was a
   place where the generated code had been right about Palow and wrong about
   the shim. `mid_repack` exists because the current model's `$unfold`/`$fold`
   hands a node back rebuilt field by field rather than as the value that went
   in, so the cursor has to be moved to the rebuilt spelling; Palow's focus
   and unfocus give back what they took, so in the Palow shim it is the
   identity. A loop invariant that mentions a local which is a *name* for a
   place -- `struct list_node *entry = &item->link;` -- was printing
   `var_entry`, a name nothing declares, because the invariant is rendered by
   the specification machinery and only the body knew the alias; it is the
   address of the place in both, and now says so. And `assert (pure p)` was
   emitted without parentheses around `p`, which is fine until `p` is a
   disjunction.

   Two of the C sources moved a read. Reading `node->next` after the payload
   has been opened is reading a field of an object that no longer exists
   separately -- the link is *inside* the item now -- so the successor is read
   first, while the node is still a node. Reading the new item's own value
   inside the insertion loop has the same shape one step further on: from
   `prepare_item` onwards the item's link belongs to the list, so the value is
   read before that, once, which is where a loop-invariant read belongs
   anyway. Both are reorderings the current model accepts unchanged.

   `break` past a local allocated in the loop stayed admitted for a while,
   and the reason is worth recording because it is not the one the message
   gave (it is resolved below). Releasing
   the locals on the way out is easy -- it is what falling off the end does.
   What a `break` costs is Pulse's promise that the loop condition is false on
   the way out, which has to be given up for the whole loop, and the invariant
   that is left binds every local existentially. So a loop that breaks and
   then claims something about a local at its exit is claiming something that
   rests on nothing, and no test on the shape of the claim separates the ones
   that survive on the invariant alone -- `break_continue/count_to_limit`
   does -- from the ones that do not.

   `--p` is a write. The emitter's record of which names a body rebinds had
   `PreDecr` grouped with the expressions that only read their operand, next
   to `Free` and `Old`, while `PreIncr`, `PostIncr` and `PostDecr` all counted
   as writes. A name that is rebound exactly once and never otherwise written
   is treated as an alias -- a second name for a place, with no storage of its
   own -- so `_arrayptr int32_t *p = a + 1; --p;` made `p` an alias for `a[1]`
   and then asked for the address of the alias itself, which is a place that
   would have to escape. Counting the decrement as the write it is gives `p`
   an ordinary pointer slot, and `array_ptr_arith/pre_decr` translates.

   A code pointer returned by a call is callable. Calling through a pointer
   needs an `is_valid` fact, which no points-to carries -- the bytes of a code
   pointer say where the code is, not what it does -- so the emitter either
   knows which function the pointer holds and seeds the fact itself, or the
   contract stated one. A third source was missing: a callee that returns a
   function pointer has to have said something about its result, and that
   statement is in context at the call site. So a local bound exactly once,
   from a call, is now callable, on the same terms as a contract-stated one:
   the pre- and post-conditions are left to slprop matching, in the callee's
   own words, and if nothing granted the validity F\* rejects the call. The
   fact that comes back belongs to nobody -- this body never owned the
   pointer, so there is no ownership for it to travel out with -- and is put
   down. `func_pointer/return_fp` translates.

   An early `return` leaves no join to reconcile. The lowering of an early
   return makes each arm of the `if` everything that is left of the function,
   so nothing follows it -- and the things the emitter refuses inside a branch
   are refused because the *other* path would have to agree about them at the
   join. An allocation is one: a block allocated on one path is not a block on
   the other, and the state after the `if` cannot say which. In a tail branch
   there is no after, so the refusal is lifted there, which is what lets a C
   function test one allocation, use it, and then allocate again.

   `dpe` is now translated whole. Two of its initialisers allocated without
   testing the result, which Palow's fallible allocator does not allow, and
   neither could report the failure: `init_l0_context` returns `void` and
   `init_engine_context` returns a handle that its contract said was always
   good. Under Palow they say what actually happens -- a boolean, with the
   context left alone when it is false, and a `_nullable _allocated` handle
   whose grant is under the nullness guard -- which is the same shape
   `derive_child_from_context` already had. The last piece was on the emitter
   side: a heap block handed to an `_out` array parameter. What `malloc`
   returns is exactly the storage view such a parameter asks for, so there is
   nothing to do going in; coming back it is full, and the block's view has to
   become the plain one or the `free` would give up the wrong thing.

   A dispatch table that arrived from a call is callable, which closes the
   last of the function-pointer gaps. `get_ops` hands back a `struct ops *`
   whose `m` field carries its own validity in a field refinement, and calling
   through `p->m` needed three things: the nullness guard spent, which is a C
   fix now that the Palow spelling of `get_ops` is `_nullable`; the validity
   taken as the author's, which the rule for a pointer bound from a call
   already does; and not putting that validity down afterwards, since here it
   goes back into the object rather than being this body's to drop.

   The witness a call through a function pointer passes is the one place where
   the emitter has to guess. How many components it has is the author's
   choice -- the spec being called through is whatever the contract weakened
   to, and two callbacks of the same C type can quantify over a unit and over
   a four-tuple -- so the only signal is which parameters point at something.
   `_plain` is the ambiguous case, and the two readings are split by where the
   validity came from: a name the contract spoke for is read narrowly, a
   pointer read out of an object widely. A wrong guess is a call F\* rejects,
   not a body that verifies for the wrong reason.

   A ghost statement is the author saying something about the state that the
   emitter has no other way to learn, and until now the emitter listened to
   only half of it. Two things were wrong. A ghost statement was *inlined* --
   the reads it needed were folded into its term -- which is right for a
   specification, a single term, and wrong for a statement, where a read in
   front of it is an ordinary step; a `ptr_read` ended up inside a `rewrite`,
   where it cannot go. And a local a ghost statement had just moved ownership
   onto was still refused on the grounds that the contract never granted it.
   Both are now fixed: reads a ghost statement needs stand as their own lines,
   and a local a ghost statement names is accessed on the same terms a spliced
   contract already gets -- if the statement did not in fact grant what the
   access needs, F\* says so. The names are collected only from the statements
   Palow keeps, not from the ones it replaces with machinery of its own, so a
   hint about the old model cannot be mistaken for a grant. With that,
   `read_selected` -- which recovers a typed pointer from a `void *` and hands
   ownership back and forth across the recovery -- translates and verifies.

   What an `_arrayptr` *parameter* owns was the last thing the two models
   disagreed about in the contract, and Palow's answer is: nothing. In the
   current model an arrayptr is a value of its own, linked to its parent array
   by an `arrayptr_pts_to` resource; Palow has no such link, because a pointer
   is an address with a provenance and carries no ownership at all. Giving
   each such parameter an `array_pts_to` of its own was an invention, and an
   unusable one -- its length was an existential nothing related to the
   parent, and a caller holding a pointer one past the end had no element to
   produce one from, so `binary_search`'s caller was asked to focus an element
   that does not exist. Under Palow the ownership such a function works
   against belongs in its own contract, where it names the parent array
   directly, and that is where `binary_search` already had it. The argument
   side follows: a name standing for an array element is passed to an
   `_arrayptr` parameter for its address alone, the focus computed for its
   spelling and withdrawn again, exactly as pointer arithmetic already did.
   Nothing else in the suite moved, which is the evidence that the grant was
   never load-bearing.

   Two tests whose pointer came back from a call are then only a matter of
   saying which element it names. `consume_returned_arrayptr_as_ref` focuses
   the element out of the array, writes its fields through the returned
   pointer and puts it back; `use_binary_search` does the same around a read,
   with the index computed from the address difference that `found` already
   bounds. Both spell the ghost steps in their own `_include_pulse` module,
   which is where a fact that only the author knows belongs. One emitter bug
   fell out along the way: a local bound once from an array was treated as a
   second name for that array whatever its declared type, so a pointer
   deliberately spelled as a pointer was read as an element.

   `binary_search` itself then follows, and it is the first function whose
   loop assigns to its own parameters. That needs entry-time storage for a
   parameter the body *writes*, for the same reason one whose address is taken
   needs it: `lo = mid + 1` inside an arm cannot allocate a slot scoped to the
   arm. It also surfaced a clause that had never been checked, because an
   admitted body checks nothing: the monotonicity invariant spelled with
   Pulse's `old`. `old` is a marker the checker resolves against a
   dereference in the precondition state, and in Palow the invariant's
   pointers are pure binders, so there is nothing for it to resolve against
   and it elaborates to `unit`. What `_old(p)` means in a loop invariant is
   the value the *function* was called with, and Palow has that value in
   scope under its own name -- the parameter. The emitter now says so rather
   than silently handing back this iteration's binder, which is what it had
   been doing.

   Array parameters use the same entry-time storage when written or addressed.
   Subscripts and output calls evaluate the current pointer, not a stale
   entry address. An unwritten output array retains its optional-element view
   and checked connection to the incoming storage. `test/array_to_ref` covers
   addresses taken inside branches, output initialization, and retargeted reads;
   `test/array_parameter_rebind_bad` rejects output calls through an unowned
   replacement pointer.

   A code address stored in the heap can be called too. The rule for an
   indirect call has not changed -- the emitter translates one exactly when it
   can say which function is being called -- but until now the only places it
   tracked were the ones with names of their own. A heap cell has no name;
   the pointer standing in front of it does, so the note is keyed on that
   pointer's place with a `*` step appended. Repointing the pointer clears
   the whole subtree underneath, which is what keeps the note honest. The
   same step also disambiguates `(*p)(...)`: where `p` is itself a code
   address this is C's older spelling of `p(...)` and the dereference means
   nothing, and where `p` points at storage holding one it is a load. Looking
   for the stored note first and falling back to the dereference separates the
   two without needing the type.

   Two arrays in a struct is the last thing an allocation was refused for
   outside the flexible-array case, and it needed the test to change as well
   as the emitter. An allocation that fails returns null, and a struct built
   out of two of them in a single brace initialiser has nowhere to put the
   check -- nor anywhere to undo the first allocation when the second fails.
   Written out one at a time and checked, it translates. What was then
   missing is that storing a block's address into a field does not move the
   block's ownership: it only gives the block a second way to be named. So
   places now carry a note saying which block they hold, alongside the one
   saying which function they hold, and a subscript or a `free` reached
   through such a field resolves to the block it names. Both notes are
   cleared by an overwrite and survive a join only where every arm agrees,
   which is what stops a stale name from outliving the thing it named.

   The local a block was allocated into carries that note like any other
   place, rather than naming the block for good (#703): after `b++` or
   `b = 0`, `free(b)` freed the recorded block instead of what `b` held. The
   note names the block by the variable its allocation was bound to, so
   `c = b; b++; free(c)` still finds it, and so does a field that kept the
   first block when `b` was given a second. A `free` of a pointer without a
   note is refused, unless the contract grants the ownership in words of its
   own; a null test, a dereference or a `_consumes` argument without one is
   about the pointer's current value. Overwriting the last pointer to a block
   does not free it: its `freeable` is left over and F\* rejects the function.

   A `break` leaves a loop from the middle, and two things have to follow it
   out. The first is the releases: the storage a local declared inside the
   body holds has to be given back at the jump, exactly as it is at the
   closing brace, and that is what the `break` now emits. The second is
   harder. Pulse's `while` carries, implicitly, that the condition is false
   on the way out; a loop that breaks has to give that promise up, and what
   the author puts in its place is an `_ensures`. Pulse takes one too -- but
   it is a *prop* over the enclosing scope, and every local a loop invariant
   talks about is bound existentially inside the invariant, so out there
   there is no name for it. A ghost reference is such a name. For each local
   the `_ensures` mentions, the emitter allocates one before the loop, pins
   it to the local's invariant binder, writes it wherever the local is
   written, and spells the `_ensures` in terms of it. Pulse then has to prove
   the claim at the ordinary exit, where the negated condition is still in
   hand, and at every `break`, where the body has just established it -- and
   after the loop the claim is restated in terms of the locals themselves,
   which is the form the code that follows can use. The mirrors are ghost, so
   none of this survives extraction. Both of the intrusive list's sorted
   inserts now translate.

   A struct that ends in a flexible array member is the one shape whose
   storage is not a fact about its type. Everything the general struct
   module is written in terms of -- `X_sizeof`, `X_claim_uninit`,
   `X_claim_zeroed` -- has nowhere to get the tail's length from, which is
   why the emitter used to give such a struct no storage layer at all and
   `admit` every function that allocated one. It now emits a separate one:
   the claims take the length as an argument, `X_flex_sizeof` reads it back
   out of the value (clamped, because an slprop's arguments are typed with
   none of the surrounding `requires` in scope), and the `freeable` a
   constructor's `_allocated` return type promises is spelled in terms of
   that rather than a constant. What arrives from `calloc` is then a struct
   already in pieces -- the tail holding the zeros, the fixed fields still
   storage -- which is exactly the state a partially written struct is in, so
   the ordinary field-by-field machinery finishes it, `gather` included. The
   one thing Palow insists on that PAL does not is that the allocation may
   fail: `vec_new` tests its result, and its return type says `_nullable`.

   `malloc` of a flexible struct is the same allocation with the tail left
   as storage, and the source has to fill it before the object is anything.
   That fill is a loop, and a loop over storage is the case the invariant
   machinery had never had to face: what the tail holds changes on every
   iteration, so it cannot ride along in Pulse's frame, and the sequence it
   holds has to be named. So the claim hands the tail back at the `option`
   view rather than hiding it, the author's `_invariant` says how far the
   frontier has got, and a local holding a block is spelled in an invariant
   by the block's own pointer -- pinned, not bound existentially, because
   binding it would lose the connection to the pointer every statement in the
   body is written against. When the loop ends, the object is about to be
   used as a value, and that is where the emitter asks that every element was
   written: `array_claim_all_somes` never names *which* values, only that
   each one is there. Whether the loop really ran to the end is the
   invariant's business, exactly as a subscript's bound is the `_requires`'s.

   With that, **every function in the test suite has a real body.**

   The last dropped contract was a `_refine` that named a *sibling* field:
   `struct vec`'s flexible tail is only as long as the `len` next to it says.
   That is not a property of the field's value, so it cannot live on the
   record type -- F\* records relate no two fields -- and the emitter had
   until now simply dropped it. It belongs on the *object*: one
   `{sn}_invariant` per struct, conjoined into `{sn}_pts_to` and into every
   `{sn}_hole_f`, so that a field can be focused and unfocused without the
   fact ever being lost, and required of every function that produces a
   points-to at a value it was handed. `focus` gets it for free by unfolding;
   `unfocus` has to be told, because the value it puts back is a field
   update, and whether an update preserves a relation between fields is
   precisely what the caller has to know.

   With that, **every contract in the test suite is translated in full.**

   The one function the emitter still refused outright took a pointer to a
   type that was only ever declared -- `struct opaque;`, with no body in the
   translation unit. The refusal was mechanical: the emitter asked for the
   pointee's storage layer and there was none. But C says the same thing
   about an incomplete type that it says about `void`: no size, no members,
   nothing to dereference. An opaque pointer is therefore the case Palow
   already handles best, since here every pointer is a `ptr` whatever it
   points at, and the address survives being passed around and handed back
   without anyone having to say what is at the other end. So a pointer to an
   incomplete type now simply has no pointee, and the ownership such a
   parameter needs is whatever the author writes by hand -- which is the
   honest answer, because a caller who knows what the type really is is the
   only one in a position to say.

   With that, **every function in the test suite is translated.**

   One thing was still being thrown away above the level of functions. The
   `$unfold`, `$fold` and `$activate` antiquotations name the ghost helper
   that takes an object apart or puts it back, and the emitter had been
   refusing them on the grounds that they name helpers of the old memory
   model. But that confuses the name with the request. What an author writing
   `$unfold(my_pair)` asks for is to open the object into its fields, and
   Palow has that operation too -- it is just called `scatter`, with `gather`
   for the way back, and a union arm reached by `focus` rather than by
   scattering because a union has only one arm at a time. So the
   antiquotations now resolve to Palow's names, which is the whole point of
   having an antiquotation instead of a literal name: a fragment does not
   have to know which memory model it was compiled against. The one helper
   Palow was missing is `{sn}_scatter`, the dual of the `gather` it already
   had; the emitter itself never needs it, because it reaches a field by
   focusing and leaves the rest of the object sealed, but a fragment that
   wants the whole object open at once has no other way to say so.

   **Nothing in the test suite is dropped, admitted or skipped any more.**

   That was true of the suite as it stood. Merging `main` then brought in
   another hundred-odd specifications -- new tests for pointer/integer casts,
   for `malloc` with a `sizeof` expression, for unreachable dereferences, and
   a large extension to the function-pointer test -- and re-opened the
   measurement, which is exactly what the measurement is for. Three of the
   new failures were not gaps but bugs, and are fixed: a function-pointer
   wrapper was calling its own target without instantiating the ghost
   arguments, which only appear inside a `pure` and so cannot be read off any
   slprop; the witness of an indirect call has the same problem one level up,
   and is now taken from the author's `$witness` hint, which is
   what that hint was always for; and a spliced contract clause was going in
   unparenthesised, so an author who wrote one whose top level is an `if`
   either had it refused or had it swallow everything stated after it. A
   ghost statement written across several lines is now flattened for the same
   reason a spliced clause always was.

   The `malloc(sizeof(*p))` cluster turned out to be about neither `malloc`
   nor `sizeof`. Seven of its eight functions were failing only because they
   did not test the allocation for null, which Palow has insisted on from the
   start and which is a fix in the C, not in the emitter. The eighth was a
   real gap: a `calloc`ed *struct* was being claimed as storage rather than as
   a value, on the grounds that an aggregate has no `_claim`. It does -- the
   byte layer calls it `_conceal`, and it is the same step under a different
   name, bytes plus a representation fact becoming a value -- and the
   representation fact is the `_repr_zero` the struct emitter has always
   written. So `calloc` of a struct now hands back something readable, which
   is what C promises, and a field of it can be read before anything has been
   written to it.

   What remains is one honest cluster: a global reached through a function
   pointer.

   **An address is observed, not written.** `(uintptr_t) p` looks like a
   conversion, and in a model where a pointer is a number it is one. Here it
   is not: `addr_of` is a `GTot` projection, deliberately unavailable to a
   program, because a model that let a program compute with addresses would
   have given up provenance before it started. So the cast is a *step* --
   `ptr_to_uintptr` -- and the emitter binds its result to a temporary before
   converting onwards to whatever integer type C asked for, which the ordinary
   integer conversions then handle.

   The question was what that step should cost. It was written to require
   `exposed (prov_of a)`, following PNVI-ae, where casting a pointer to an
   integer is exactly what exposes its allocation. That reading is right about
   C and wrong about where the obligation belongs: `expose` needs ownership,
   because ownership is how the model knows *which* allocation is meant and
   that it is still live, and most pointers that get cast own nothing at all
   -- a `_plain int32_t *`, a `void *`, an `_array` parameter. Requiring it
   would have made a cast that C imposes no condition on into one only a
   privileged pointer could perform.

   So the requirement moved to where it is actually needed. `ptr_to_uintptr`
   now asks for nothing and promises only the address; `expose` remains, and
   the round trip back through `uintptr_to_ptr` still needs both `exposed` and
   `in_footprint`, both of which still come from ownership. The cost is one
   ghost statement in the rare program that makes the round trip, and the
   benefit is that the twelve pointer-to-integer conversions in the test suite
   -- through typedefs, through `void *`, off a local's address, off an array
   parameter, off a call's result -- are all just code now.

   **A global's state is part of the witness.** A function reached through a
   pointer was refused a wrapper whenever it touched a mutable global, and the
   reason was that the wrapper's witness -- the tuple a caller of `call_div`
   hands over to say which state the callee is being given -- was built out of
   the parameters and the ghost arguments only. A global's ownership comes in
   as a conjunct C never wrote, at a ghost value C never named, and that value
   is no less part of what the caller is handing over for being invisible in
   the source. Putting it in the witness is the whole fix; the four
   `global_live_*` functions get wrappers, and their callers call them.

   **`&g` denotes something in a contract.** A mutable global's address is a
   closed term the model publishes, so a contract may name it. It owns
   nothing by saying so -- an address is not a permission -- but it is what a
   spliced ownership clause about a global has to start from.

   **A contract that splices may have granted anything.** The body's rule for
   dereferencing a parameter was that the contract has to say it owns the
   pointee, which is right, and which was being applied even to contracts
   whose ownership is spliced Pulse the emitter cannot read. Those already
   had the right answer everywhere else: say nothing, emit the access, and
   let slprop matching decide -- if the splice did not grant it, F\* rejects
   it, which is where the honesty is. The same now goes for a parameter a
   *ghost statement* in the body speaks about, which is how an unreachable
   dereference gets its ownership: the path condition is contradictory, so
   `rewrite emp as int32_t_pts_to p 1.0R 0l` is justified, and Palow having no
   free `live` predicate to rewrite to instead turns out not to matter.

   As of this milestone: **1083 specifications, 1063 of them with real bodies,
   0 admitted, 0 contracts dropped, 20 external, 0 functions skipped**, plus **18 `_pure`
   functions emitted as F\* terms** (15 definitions and 3 `assume val`s). The generated `swap` is
   line-for-line the
   hand-written `swap_addressable` in `Examples`, which is the check that
   mattered.

   Emitting this much settles the part of the port that carries the model
   decisions, and demonstrates the payoff claimed in the overview: a
   parameter's F\* type is `ptr` regardless of how the pointer is used, so the
   pointer-kind inference in `elab` has nothing left to decide.

   The `admit()` reasons, in order, are what to do next. Inline Pulse (35) has
   to be re-expressed against the new predicates and is a source change, not a
   translator change. An indirect call through a pointer whose target the
   emitter cannot see (6), a call through a function pointer (4) and a missing
   `__fp` wrapper (2) are three problems rather than one: a callback
   parameter's contract arrives in a `_refine` written as inline Pulse, a
   local struct's field needs the target noted per path, and a function with a
   pointer parameter needs a witness type in its wrapper. Signed arithmetic is refused on purpose: its
   overflow obligation is discharged by the `_requires` clause, and emitting it
   where that clause did not translate would produce failures that say nothing
   about the memory model. Seven more are functions this file only *declares*,
   whose `admit()` is the trusted specification and not a gap.

   Three of the remaining clusters have a design in them rather than just work,
   and it is worth writing them down before starting.

   **An array local.** `int a[10];` needs storage the same way a struct local
   does, but element by element rather than field by field, and the elements
   are not initialised together. The neat way to say this is to reuse
   `array_pts_to` at a different representation:

   ```
   let maybe_repr (t_repr: t -> bytes -> prop) (esize: nat)
                  (x: option t) (b: bytes) : prop =
     match x with
     | None   -> len b == esize
     | Some v -> t_repr v b
   ```

   An array local is then `array_pts_to (maybe_repr t_repr esize) esize a 1.0R
   xs` for `xs: Seq.seq (option t)`, and *every* existing combinator --
   `array_split`, `array_join`, `array_focus`, `array_unfocus` -- applies
   unchanged, because none of them looks at the representation. Allocation is
   one generic proof and needs no unrolling per length: `mem_stack_alloc
   (esize * n)` gives `esize * n` bytes and `Seq.create n None` is the
   sequence they represent. A write to `a[i]` focuses the element, goes down to
   raw bytes, comes back up through `t_write_uninit`, and unfocuses at
   `Seq.upd xs i (Some v)`. A read needs `Some? (Seq.index xs i)`, which is
   exactly C's rule that reading an uninitialised object is undefined -- and
   note that it becomes a *proof obligation* rather than a translator refusal,
   which is the right shape: the emitter stops having to track initialisation
   at all, and the sequence carries it.

   The same predicate is what a partially initialised *struct* local wants, and
   for the same reason. The `init` flag on a slot is per object; a struct wants
   it per field, and the honest way to get that is for each field's points-to
   to say whether it holds a value, not for the translator to remember.

   **A function pointer.** `Pulse.Lib.C.FuncPtr` already models one, and
   nothing in it is about memory: a `func_ptr a b` is an abstract *value* with
   a pure `valid f div pre post` relation to a Pulse specification. That part
   transfers to Palow unchanged. What was missing is the storage: a function
   pointer held in a local, a field or an array needs a representation in
   `sizeof(void (*)())` bytes, and the question was whether that should be one
   representation per C function type -- matching `sizeof`, and matching how
   every other type is handled here -- or a single opaque code-pointer pattern
   that a cast reinterprets. *Settled: a single type.* A function pointer is
   just a `ptr`, by the same argument that collapsed the type-indexed reference
   type: it is what an implementation does, it is what provenance already says
   about an address, and it makes storage free rather than a per-function-type
   axiom. The spec a pointer satisfies is not carried by its representation but
   by the separate pure `valid` relation, so nothing is lost -- recovering a
   stored callback's spec was never going to come from its bytes anyway.

   **A mutable global.** An immutable one is published as an F\* constant and
   needs no ownership, which is why it works today. A mutable one has storage
   that outlives every function, so someone has to own it, and C gives no
   syntax to say who. The two candidates were an invariant -- correct for a
   global a concurrent program shares, but it forces every access into an
   atomic block -- and a `pts_to` that the caller passes in, which matches how
   the rest of Palow works but means the contract of every function that
   touches a global grows a conjunct the C source never wrote. *Settled: pass
   the `pts_to` in.* The awkwardness is real and lands entirely at `main`,
   which has no caller to get the ownership from; in exchange the model can
   express the lifecycle real C programs actually have -- uninitialised, then
   unsynchronised mutable access from the main thread during start-up, then
   synchronised or read-only access from every thread -- which an invariant
   fixed at one shape cannot say at all. The remaining piece is static
   initialisation: until a global's initialiser can be published at any type,
   an owned global arrives at an arbitrary value, so only the globals this file
   actually writes are owned.

   `_pure` functions are F\* definitions, not Pulse `fn`s. This was the last
   structural divergence from the existing translator, and it mattered for the
   same reason it does there: a `_pure` function is the vocabulary a contract
   is written in, so it has to be a *term* an `_ensures` or an `_assert` can
   mention. Pulse rejects a `fn` in a specification -- "cannot find
   rewrites\_to in post" -- because a computation has no value until it is
   sequenced. So a `_pure` definition is translated to
   `let func_f (var_x: T) : Pure R (requires ...) (ensures fun ret -> ...) = e`,
   where `e` is the body as one expression: an `if` becomes `if/then/else` with
   the continuation duplicated into both arms, and a local becomes a `let`.
   The contract translator is reused verbatim for the body, which is the point
   -- a pure body and a specification are the same language. When the
   definition does not come out (inline Pulse, an untranslated `_requires`) the
   function falls back to the Pulse `fn`, so only specifications that mention
   it are lost, not the ability to call it. 15 of 17 `_pure` functions in the
   test suite come out as definitions, including the recursive ones, whose
   `_decreases` becomes F\*'s. A `_pure` function that is only *declared* here
   -- `pal_c_assert_enabled` in `pal.h` is the one that matters -- becomes an
   `assume val` at the same type, which is a term too and so may equally be
   mentioned in an `_assert`; a caller could rely on nothing but the contract
   in either case.

   Nothing is ever lifted out of an `_assert`. An `_assert` is a
   specification: it does not run, and translating it must not make the program
   do something it would not otherwise do. Turning `_assert(f(x) > 0)` into
   `let t = f x; assert (t > 0)` adds a call, and a C function may have side
   effects, so an assertion that calls a function which is not `_pure` is
   refused rather than rewritten. A loop guard is the opposite case: `while
   (f(i))` calls `f` on every iteration, so lifting the call out would run it
   once, and Pulse accepts a computation in the head of a `while`. The guard
   therefore keeps the call exactly where the source put it, which is what
   makes the six functions of `test/func_call_guard` translate.

   Three narrower fixes came with it, each a case of a wrapper hiding a type.
   `resolve` follows typedefs but deliberately not the annotation wrappers, so
   `_plain int32_t *` never reached the pointer case of the operator table and
   `a == b` on two `_plain` pointers was refused as "an operator on a pointer"
   even though `ptr_eq` was right there; operators and literals now go through
   a `peel` that strips `_plain`, `_refine` and `_nullable` as well, since an
   operator is chosen by the underlying scalar type alone. `true` and `false`
   are macros for the literals `1` and `0` at type `_Bool`, so integer literals
   had to be given a `_Bool` case. And C's conversions to and from `_Bool`
   -- `(_Bool) n` and `(int) b` -- are now translated in contracts, neither
   being able to lose information.

   Substituting a read back into an `assert` is only sound for a read.
   The rule had been "if every line the operand emitted was a simple `let`,
   inline them all", which is right for `t_read` (whose postcondition says
   `rewrites_to`) and wrong for a call (whose postcondition says nothing of the
   sort). The two are now distinguished, and a call keeps its binding.

   Three things about *contracts* were wrong, and between them accounted for
   more admitted bodies than any translator feature.

   A contract that measures signed arithmetic now says the mathematical
   result. `_ensures(return == a + b)` had been refused outright, on the
   principle that a contract must not describe an operation the body would not
   perform; but that is the wrong reading. Signed overflow is undefined, so on
   every program C defines `Int32.v (a `+` b)` and `Int32.v a + Int32.v b`
   agree, and the second is a total term whose typing does not need the
   `_requires` -- which matters, because Pulse does not have the `requires` in
   scope when it types the `ensures`. Unsigned arithmetic wraps and is
   defined, so it keeps its operator. C has no negative literals either, so
   `-1000` arrives as a negation of `1000` and had to be recognised as the
   literal it is. Together these unblocked 15 bodies.

   `NULL` is the integer literal `0` at a pointer type, and is translated to
   `null`. Any other integer at a pointer type is manufacturing an address,
   which the model deliberately does not let a program do.

   `_plain` means the function owns nothing behind the pointer. Palow had
   been granting a points-to for every pointer parameter regardless, which is
   exactly backwards: `_plain` is the annotation a source writes precisely so
   that a caller may pass `NULL`, and the existing translator emits no slprop
   for it. The bug was invisible until `NULL` became translatable and
   `check_null(NULL)` turned into an unprovable `int32_t_pts_to null`. Dropping
   the grant *raised* coverage by nine bodies, because a weaker contract is
   easier to call; a body that dereferences a `_plain` pointer is now refused,
   which is what the annotation asked for. `_nullable` is refused for the same
   reason, and will stay refused until `unless_null` appears in contracts.

   Subscripts are translated. `a[i]` on an array parameter is not a read but a
   six-line sandwich -- discharge the offset's `fits` fact, `array_focus`, trade
   the generic element predicate for the type's own, do the machine operation,
   trade back, `array_unfocus` -- and that is the honest cost of a byte-level
   model: the array really is in pieces for the duration of the access. All six
   lines are mechanical, and the model was shaped so that they can be: the value
   never appears in them, so the emitter never has to name `Seq.index xs i`.
   `*p` on an array parameter goes down the same path, since it is `p[0]`.

   A local array pointer and an active union member containing one use the
   same element operations at the pointer's current value. Reading the
   pointer grants no ownership: the context must still supply the array
   predicate and the index bound. In particular, reassigning a local must not
   keep indexing its earlier target. `test/array_update` checks rebinding
   between two owned arrays and access through a union's active pointer arm;
   `test/local_array_unowned` rejects access through a non-NULL pointer with
   no owned array. This does not read an inactive union arm or add overlay
   support.

   Forming `&a[i]` is different from accessing `a[i]`: it computes an address
   without focusing or reading a cell. This also permits a one-past pointer
   and an address into partially initialized storage. Actual calls that
   require a single indexed pointee still borrow it for the statement,
   including calls through a function pointer and through a local alias.
   `test/array_update` checks these cases and `test/array_address_unowned`
   checks that forming the address does not grant the right to read it.
   Pointer arithmetic retains Palow's existing total-address semantics.

   Two obligations are not the emitter's to discharge. `i < Seq.length xs` can
   only come from the function's own `_requires`, so a subscript in a function
   whose contract did not translate is refused (7) rather than emitted to fail.
   The offset's `esize * i` needs to fit in a `size_t`, which `array_offset_fits`
   derives from the ownership itself. `test/palow_array` covers reads, writes,
   a read and a write through one array, and two arrays at once.

   The dropped contracts are a shorter list, and none of them is about memory.
   Arithmetic on machine integers inside a contract (32) is refused because
   `Int32.v (a + b)` is not `Int32.v a + Int32.v b`: for unsigned types the C
   operation wraps, and for signed ones the equality holds only under the
   no-overflow assumption that the surrounding contract is there to establish.
   Distributing it would silently change the specification, so it waits for a
   translation that carries the modulus. Inline Pulse (17) and calls to
   functions whose own contract is not translated (13) are the same problems as
   in the bodies.

   Structs are translated, and the generated shape is a deliberate departure
   from the byte-level definition in `Pulse.Lib.C.Palow.Aggregate`. There a
   struct's points-to is one `mem_pts_to` over the whole object with a `_repr`
   relating it to the field values, and the split is a chain of `mem_split`s
   plus enough `slice` reasoning to line the pieces up. That is the right
   definition for reasoning about representation -- type punning needs it -- and
   the wrong one to generate, because then every field access would carry that
   proof.

   So `struct_S_pts_to` is generated *as* the separating conjunction of its
   fields' points-to predicates, and the split and join are an `unfold` and a
   `fold`. Per field there is a hole predicate and a focus/unfocus pair, which
   is the same triple the array combinator has, on purpose: a field access and
   a subscript are the same operation on a sub-range and the emitter should not
   have to tell them apart. The byte-level view is still reachable -- each
   field's `t_reveal` gives its bytes and `mem_join` puts them back -- but
   deliberately rather than by default, which is the principle the scalar layer
   already follows.

   What the generated shape does not say is anything about padding: a struct's
   ownership is its fields', not its bytes, so it falls short of the whole
   object by however many bytes clang inserted between the fields. That is
   enough for field access, which is all the translator does with it. A
   whole-object `memcpy`, a `free`, or an array of structs needs the byte-level
   `_repr`, and arrays of structs are refused for exactly that reason.

   A fixed-size array field is the one field shape that is not a single
   points-to. In C `T f[N]` inside a struct is N elements of storage rather than
   a pointer, so the field owns a whole `array_pts_to`, and its length goes into
   the record type as `(s: Seq.seq T { Seq.length s == N })` rather than into a
   side condition -- which is what makes `Seq.upd` through it obviously
   length-preserving. Focus and unfocus are unchanged: only the predicate a
   field owns differs, not how it is opened.

   That makes `s->f[i]` a composition of two focuses, and it is worth noting
   where the bounds obligation comes from in each. An array *parameter*'s length
   is whatever the caller passed, so `i < Seq.length xs` can only come from the
   function's own `_requires`, and a subscript in a function without one is
   refused. An array *field*'s length is in its type, so it needs no help at
   all.

   The other thing this exposed is that ownership has to come from somewhere.
   `s->next->x` and `**p` read a pointer *out of memory* and then dereference
   it, and nothing in the translated contract grants ownership of what it points
   to; the caller would have had to say so in a `_requires` that is not
   translated. Such dereferences are refused with that reason rather than
   emitted to fail. Only a parameter's pointee is owned, because only
   parameters appear in the contract. `test/palow_struct` covers reads, writes,
   two fields of one struct, mixed field widths, and two structs at once.

   Merging the main line brought four tests that exercise function pointers
   and mutable globals harder than anything before them, and each found
   something.

   An indirect call now writes its witness out as a tuple spine. The witness
   is the tuple of implicits the callee's wrapper quantifies -- one component
   per pointer parameter, saying which object it is being handed -- and the
   caller does not have to know the values: the ownership in its context says
   what they are, and slprop matching reads them off. What it does have to
   know is the *shape*, because Pulse solves a hole standing for a witness
   leaf but not one standing for a whole tuple: the projections the callee's
   contract applies to it cannot reduce until the hole is a real tuple, so a
   single hole stays stuck no matter what the context offers. Writing `(hide
   (_, _))` instead of `_` turns one stuck hole into two solvable ones, and
   the emitter built the wrapper, so it knows the arity. A one-component
   witness was already inferrable, which is why this only showed up once a
   test called through a pointer to a function owning two objects.

   A mutable array global now publishes its address. Palow had emitted a
   module only for an array global that is `const` with a known initialiser,
   on the reasoning that such an array is a sequence constant and not an
   object; but the address is what a contract naming the array needs, whatever
   is stored there. Without it the generated contracts referred to a name
   nothing defined. Ownership is unchanged -- it is threaded by hand through
   `_live` and assumed at the entrypoint -- and the address is the only thing
   the declaration has to contribute.

   An array subscript now checks that its bound is available before emitting.
   The rule was already there for an array *parameter*, whose extent is
   dynamic and whose bound can only come from the function's own `_requires`;
   the path that reaches a global array had been left out, so a body with a
   dropped contract would index into it and fail. A constant index into an
   array whose extent is in its type still goes through, since it carries its
   own bound.

   Two of the new tests are on the backlog rather than translated: their
   hand-written Pulse -- in one case a whole directory of it -- is written
   against the old memory model, and they carry the marker that says so.
   `Pulse.Lib.C.Palow.FnPtr` gained the `weaken` generalization across witness
   types and the `frame` axiom that the main line added to its counterpart,
   so the two function-pointer libraries stay in step.

   A contract can now talk about a mutable global's contents, and not only
   about holding it. The conjunct that hands the ownership over already named
   the value -- `gval_g` before, `gval_g'` after -- so all that was missing
   was letting a specification reach it: `g[i]` and `g._length` now resolve
   against that binder exactly as `p[i]` and `p._length` resolve against a
   pointer parameter's. Nothing in the translation of a pointee ever depended
   on there being a pointer; what it needs is a term for the contents, and the
   ownership conjunct supplies one. A loop invariant says it with the same
   words, which it should, an invariant being a contract about one point in
   the body.

   An array global whose extent this file does not know -- `extern T g[]`,
   sized in the defining unit -- is owned like any other array. The extent
   only refines the sequence's length, and where it is absent a contract that
   needs a bound states one, as it must for an `_array T *` parameter anyway.
   Such a global is also kept rather than dropped as immutable: the rule that
   a global nothing here stores through is better published as a value than
   owned assumed there was a value to publish, and for one declared `extern`
   there is not -- the initialiser is in another unit. `_live(g)` in the
   source is the author asking for the ownership, and that is now enough to
   keep it.

   GNU's `a ?: b` translates at every type Palow has. It is an infix
   operator like any other -- `a \`elvis_int32\` b` -- because PAL binds the
   left operand to a name before applying it, so what the definition
   duplicates below its `if` is a value and not a computation, which is the
   whole content of "evaluated once". On a pointer it is the one truth test C
   has that is not a comparison with the integer zero, and under Palow the
   only form it could take: a pointer's value is not a number, so "nonzero"
   can only mean "not null".

   An array reached through a second name is the same array. `T *p = a;` is
   C's array-to-pointer decay, and it copies nothing: `p[i]` and `a[i]` name
   one object. Palow used to give `p` a slot of its own, which meant loading
   from `a` as if it were a pointer and then owning a pointer whose pointee is
   an element -- ownership no contract grants, and none has to, because the
   contract already granted the array. Such a local is now recognised as a
   name rather than as storage, exactly as an alias `q = &x` already was, and
   its declaration and its one assignment emit nothing. In the same spirit a
   subscript may now be the base of a field access, `a[i].f`, for every kind
   of array the emitter knows -- a parameter, a local, a mutable global, an
   allocated block -- and not only for an array parameter, which is the one
   case the old gate happened to ask about.

   A mutable global's name is a value in a contract. The conjunct that hands
   its ownership over already names what it holds; all that was missing was
   letting `x` in a specification mean that name, as `*p` already meant the
   pointee of a pointer parameter. An array global is deliberately not
   included: there the name is a decayed pointer and not a value, and
   `buf[i]` reaches the contents by the route it already had. With that,
   `test/global_mutable` -- read, write, read-modify-write, a call that
   threads the permission, a write through `&x`, and a struct-typed global
   whose fields the postcondition constrains one at a time -- translates with
   nothing dropped.

   A `sizeof` in a contract is the same literal the body emits. Milestone 3
   made every size a concrete number from clang's ABI, which is exactly what
   makes `return == sizeof(int)` provable rather than merely consistent, but
   the contract translator had never been taught the two expression forms.
   Along the way it became clear that a size needs no *representation*:
   `sizeof(double)` and `sizeof` of a union with a `double` arm are answerable
   numbers even though Palow models neither type, so clang's layout for every
   aggregate is now recorded whether or not the aggregate is modelled.

   A partial operator states its own definedness. C's shift is undefined
   when the count reaches the width, and its signed arithmetic when the
   result does not fit; the source says so in a `_requires`, and a body may
   lean on that clause because Pulse puts it in scope. A *contract* clause
   may not: F\* types the clauses independently, so `return == (a << b)` was
   an application whose own typing had nowhere to look, and the whole
   contract was dropped -- which then took the body's `_requires` with it and
   cost an admit as well. The obligation is now stated in the clause that
   needs it, conjoined to its own left: `p /\ q` types `q` with `p` assumed,
   which is precisely the scope the application was missing. The clause is
   then a stronger statement than C's and provable from the `_requires` that
   motivated it. (`size_t` once owed the same for `+`, `-` and `*`, its F\*
   operations being the checked ones; it now wraps as C's unsigned arithmetic
   does -- see item 53 -- and owes only the shift and division guards.)

   A cast from a specification type reads as the number it already is. PAL
   writes `arr[(size_t) ((_specint) (len - j) - 1)]` when the author wrote
   `arr[len - j - 1]`, and that cast has no content: the mathematical integer
   is what was meant. Reading it that way rather than as `SizeT.uint_to_t n`
   is not merely simpler but necessary, because the alternative carries a
   typing obligation the clause cannot discharge -- a guard conjoined at the
   top of a clause cannot mention a variable the clause binds itself, and
   these casts appear under exactly such a `_forall`. `test/reverse_test`'s
   specification now translates in full.

   A loop body is a scope. Declarations inside one never reached the
   environment, so the first use of such a local failed to typecheck and the
   whole function was admitted -- which is why `test/reverse_test`, the
   showcase for array ownership, had no body at all. Extending the
   environment as the body's statements go by, and releasing the storage they
   declare at the closing brace, is what a branch already did; a loop simply
   had not been given it.

   With bodies emitted, two things that had never been exercised turned out
   to be wrong. `_old` inside an invariant meant the current iteration's
   value rather than the function's entry state, which for `reverse` made the
   invariant say every element equals itself -- a statement that is both
   useless and false of a half-reversed array. It now resolves to the
   signature's own ghost binder, which is in scope throughout the body and is
   what `_old` means everywhere else.

   And an invariant covered every local in scope, which is a disaster for the
   ones the body does not touch: a local bound existentially and constrained
   by nothing is a local whose value the loop has forgotten. Pulse's frame
   rule already carries what the body leaves alone, and carrying it *outside*
   the invariant is the only way its value survives. The invariant now covers
   exactly the locals the body may write and the ones a clause names, which
   is why an inner loop no longer destroys what the outer one knows --
   `test/do_while`'s nested `continue` is the case that found it. Invariants
   got considerably shorter as a side effect.

   `test/reverse_test` -- an in-place array reversal with a real invariant
   over the permuted contents -- now translates and verifies end to end.

3. **Done for `sizeof`/`alignof`.** Sizes and alignments now come from clang's
   target ABI and are emitted as concrete `SizeT` literals;
   `Pulse.Lib.C.Sizeof` is deleted. Field offsets are collected from clang too
   but are not consumed yet — they are what milestone 4 needs.
4. **Done for structs; unions and byte-level struct `_repr` remain.**
   Aggregates: struct `*_repr` and field split/join with and without padding,
   the generic array combinator with per-element focus, flexible array members,
   and unions with the type-punning acceptance test. The translator now
   generates a Palow type per struct -- record, layout constants, points-to and
   per-field focus/unfocus -- and translates field access in bodies and field
   projection in contracts. What remains is the byte-level `_repr` per struct,
   which arrays of structs and whole-object copies need, and unions.
   Fixed-size array fields are covered, and so are bit-fields: the model gives
   them no address, because C does not, and makes the storage unit they share
   the object instead. Flexible array members are covered too, with the
   length living in the value rather than in the type, and a `_refine` on the
   member may name its sibling fields -- which is how the length relation
   that makes the idiom usable gets stated.
5. **Done for single objects.** `malloc`/`calloc`/`free` are ordinary
   specifications and the translator emits calls to them: `malloc(sizeof(T))`
   is a `malloc t_sizeof` and nothing about `T` reaches the emitter except its
   size. What remains is array and flexible-array allocation, `free` of a
   `_consumes` parameter, deleting the `Malloc`/`MallocArray`/`MallocFlex` IR
   nodes, and deleting `_core_ref`.
6. *Done for the model.* Custom allocators, with their own `freeable`
   predicates.
7. **Done for the model.** `exposed` / `uintptr_t` round-trips, `memcpy`, and
   stored pointers (`ptr_repr`, `ptr_read`, `ptr_write`). What remains is
   emitting casts between pointers and `uintptr_t` from the translator, which
   is blocked on milestone 2.
8. **Done for the model.** Effective types: `ctype`, the per-byte index,
   `access_ok` and the store rule, with the union, array and integer/pointer
   punning theorems. The index is reserved in layer 0 as `mem_pts_to_at` but is
   not yet enforced by the typed loads and stores.
9. **Done.** Make a weakening a hard error. Every `admit()`, dropped
   contract and skipped function the emitter produces today is a *deliberate*
   escape hatch, so that a partially finished port still typechecks and the
   count of them is the coverage measurement. That is right while the port is
   in progress and wrong the moment it is finished: silently emitting a
   specification weaker than the C source asked for is exactly the failure
   this whole development exists to avoid. So the last milestone is to turn
   `--palow` strict -- every one of these becomes a diagnostic and a non-zero
   exit -- with the escape hatch retained behind a flag for measurement runs.

   What made this small is the discipline the measurement already imposed:
   there is exactly one way for the emitter to fall short of a C declaration,
   and it always prints, in the generated file, as one of four markers. The
   generated text is therefore a complete record of the translation's gaps, so
   the strict check reads the markers back and reports each as an error at the
   C declaration the module came from. `TranslationErrors.fst` then carries
   `assert False`, which is how PAL has always turned a translation failure
   into a verification failure. `--palow-permissive` puts the comments back
   without the errors, which is what a coverage run wants; `palow-check.sh`
   does not use it, because with no gaps left the census and the check agree.

   Two markers that look like gaps are deliberately not counted: `external:
   the contract is assumed` is a declaration with no body to translate, and
   `is not an F\* definition` is a `_let` the model passes through.

   (`palow-check.sh` did stop using it, for one run. It uses
   `--palow-permissive` again now that it is a census rather than a check --
   see milestone 10.)

10. **Done.** Make Palow the model. There is no longer a reason for it to be
    the flag: it translates every test in the suite, with no admitted body, no
    dropped contract, no skipped function and no dropped module, and it says so
    loudly when it cannot. So `pal` emits Palow, `--old-model` asks for the
    previous emitter, and a test built with `make -C test/foo` -- or opened in
    an editor, which reads the same `out/` and `_cache/` -- is a Palow test.

    The old model does not go away with the flag. It is still what PAL ships
    to anyone who has not moved, and code that is not exercised stops working,
    so the suite runs a second time against it: `make -C test MODEL=old`,
    writing to `out_old/` and `_cache_old/` so that the two passes never
    contend for a directory, and `make test` runs both. A test whose
    annotations are written for Palow carries a `palow-only` marker and the
    old pass skips it -- the marker used to mean the opposite, which is a fair
    summary of what changed.

    Two smaller things follow the default. A test that ships hand-written F\*
    has it under `helpers/`, and `helpers/` now means Palow's copy; a test
    whose helpers name the old model's predicates keeps *that* copy under
    `helpers_old/`. Which one is on the include path is chosen by the model
    rather than by the caller, so the C never has to know. And
    `palow-check.sh` becomes purely a census: the per-test Makefiles already
    verify Palow, so what it adds is the count, which is why it runs
    `--palow-permissive`.

11. **The acceptance tests move out of the model and into C.** Four of the six
    acceptance tests above had only ever been proved as Pulse programs under
    `pulse/`. That is enough to show the model supports them, but not that PAL
    does: the emitter sits between the two, and the thing being evaluated is
    the pair. Each now has a C test that goes through the translator —
    `test/xmalloc`, `test/union_pun`, `test/pool_alloc` and
    `test/memcpy_transport` — and the model modules stay as the readable
    statement of what is being claimed.

    Only one of the four needed emitter work. The union pun is generated with
    the union: for a scalar member `l` and a struct member `m` whose leading
    field `f` has `l`'s type, `emit_union` emits a step between the two views,
    and reads route through it. It has to be stated at the *field* and not at
    the whole member, because in
    `union { uint32_t x; struct { uint32_t y; uint32_t z; }; }` the bytes
    behind `z` are never written, so there is no struct value to pun to — and
    that is exactly why `a.z` stays unreadable, which is what C promises. The
    other three needed nothing: they were expressible in the annotation
    vocabulary as it already stood, which is the more interesting result.

    The census is 1097 specifications, 1076 with bodies, 0 admitted, 21
    external, 0 skipped.

12. **Interfaces come back.** Palow wrote only a `.fst` per module. The old
    translator writes a `.fsti` for every function too, and the difference is
    not cosmetic: without one, a caller's checked file depends on the callee's
    *body*, so editing a body re-verifies everything downstream of it and a
    module that merely names a function drags its implementation in. With one,
    the dependency is on the contract, which is all a caller was ever entitled
    to rely on.

    The interface is the same text as the implementation's signature, so it is
    taken from the same string rather than re-emitted -- the two cannot drift.
    Two things are left out. A `_pure` function is an F\* `let`, not a Pulse
    `fn`; hiding its definition behind an interface would hide the only thing
    callers reason with, so it keeps none. And a `decreases` belongs to the
    definition rather than to the contract: F\* rejects one in an interface,
    and the measure that justified a function's recursion is no business of
    its callers.

13. **A custom allocator with no type in it.** Acceptance test 1 is
    `void *xmalloc(size_t n)`: an allocator that does not know what its caller
    will store, used exactly where the client would have written `malloc`. The
    model already had everything it needed — `mem_pts_to` at `uninit n` plus
    `freeable` *is* the contract — and three small pieces of the emitter did
    not.

    First, `malloc` was only recognised through the shape `(T *) malloc(sizeof
    (T))`, so `void *p = malloc(n)` was translated as a call to an undeclared
    C function and an assumed `Func_malloc` module was published beside it,
    with an `emp` contract that said nothing and counted as one more assumed
    function. A call to `malloc` with no type to claim at is now the model's
    `malloc` returning bytes, and the `<stdlib.h>` declarations of `malloc`,
    `calloc` and `free` no longer generate modules of their own: they are
    primitives the model axiomatizes, not C functions this translation calls.

    Second, `_allocated` on a `void *` return used to be an error, because it
    is rendered as `freeable p (sizeof T)` and there is no `T`. It is now the
    caller's business: the callee promises a block and says nothing about its
    type, and the *caller* claims it at the type of the variable it is
    assigning to, exactly as it would have claimed a `malloc`. A `void *`
    return with `_allocated` and no `_ensures` is rejected, since nothing would
    then say how much storage the caller gets.

    Third, a call that does not come back. `if (p == NULL) xabort();` is a null
    check and not a fork, but only if the emitter knows that the arm calling
    `xabort` has no state to join — otherwise it demands that the surviving arm
    free the block, which is right for `if (!p) return NULL;` and wrong here.
    A function whose postcondition is false cannot return, since there is no
    state it could return in; that is what `_Noreturn` means, and `_ensures(0)`
    says it in the vocabulary a contract already has, so a caller learns it
    from the contract rather than from an attribute the IR would have to carry.
    A call to such a function is followed by Pulse's `unreachable ()`, which
    turns the `pure False` it left behind into the right to go on — including
    the right to keep whatever ownership that path was still holding, so a
    diverging arm releases nothing and the join takes the other arm's state
    whole.

    The census is 1100 specifications, 1078 with bodies, 0 admitted, 22
    external, 0 skipped.

14. **A struct that hands out its own storage.** A pool allocator built on a
    flexible array member —

    ```c
    typedef struct { size_t begin, end; unsigned char data[]; } pool;
    void *pool_alloc(pool *p, size_t n) {
        if (n > p->end - p->begin) return NULL;
        void *x = &p->data[p->begin];
        p->begin += n;
        return x;
    }
    ```

    — is the first program whose ownership the generated predicates cannot
    describe at all. `struct_pool_pts_to a perm x` is one slprop over the whole
    object, which is the right shape for a struct a caller hands over and gets
    back; it is the wrong shape for one that owns storage it hands out, because
    after the first hand-out no single term describes what is left. The tail is
    pinned at `a +! offsetof_data`, so carving from the front of it cannot be
    said in the value at all.

    So the contract says it instead:

    ```
    unfold let pool_inv (a: ptr) (b: SZ.t) (e: SZ.t) : slprop =
      exists* (sz: SZ.t) (bs: bytes).
        size_t_pts_to (a +! struct_pool_offsetof_begin) 1.0R b **
        size_t_pts_to (a +! struct_pool_offsetof_end) 1.0R e **
        struct_pool_padding a 1.0R **
        mem_pts_to ((a +! struct_pool_offsetof_data) +! b) 1.0R bs **
        freeable a sz ** pure (...)
    ```

    What has been handed out is not mentioned, which is exactly what makes the
    chunks independent of the pool and of each other.

    The emitter reads this off the contract rather than off a new annotation:
    **a struct whose field offsets the hand-written Pulse names, and whose
    points-to it never names, is one that is owned in pieces.** Naming an
    offset *is* naming a field's storage separately, so the rule is the
    question. It is asked of the file's `_include_pulse` helpers as well as of
    each signature, since a helper is part of every contract that uses it, and
    a function whose own contract does name the whole object opts back out.

    Four places then behave differently. A field access emits no
    `_focus`/`_unfocus` pair — there is no whole to open, so `p->begin` is a
    `size_t_read` at `p +! offsetof_begin` and nothing else. `&p->data[i]` is
    address arithmetic with no `array_focus`: the element's ownership is not
    the emitter's to hand out. A freshly `malloc`ed flexible struct gives its
    tail up for bytes at the allocation site instead of gathering a value at
    the end. And `free(p)` emits the `free` alone, because reassembling the
    block is a ghost step only the author can take — only the author knows
    everything has come back.

    The resulting bodies are the C, transliterated: `pool_alloc` is two reads,
    a comparison, one pointer sum, one write, and two ghost steps (`mem_split`,
    and a `rewrite` that makes Pulse's syntactic matcher use `add_add`, which
    since item 86 is called explicitly). `test/pool_flex` verifies `pool_new`, `pool_alloc` and
    `pool_free`.

    Translating the program also turned up a frontend bug worth recording:
    `malloc(sizeof(pool) + max_alloc)` silently dropped the `+ max_alloc` and
    allocated a bare `pool`. That is worse than any of the four weakening
    markers, because it is not a weaker translation of the program — it is a
    different program. The trailing term is now either recognised (`n *
    sizeof(elem)`, or `n` itself when the element is a byte) or reported.

    The census is 1103 specifications, 1081 with bodies, 0 admitted, 22
    external, 0 skipped.

15. **The client of a pool.** Finishing the program needs two more things, one
    in the emitter and one in the contract.

    In the emitter, the `void *` rule of milestone 13 was tied to `_allocated`,
    and `pool_alloc` allocates nothing — it hands out a piece of something it
    keeps. But `_allocated` was never what made the rule work: the claim is
    driven by the `mem_pts_to` the contract grants at the return, and
    `_allocated` only adds the right to `free`. So the rule is now: **a `void *`
    return whose contract grants `mem_pts_to` at the return value is claimed at
    the caller's type**, allocated or not. `int *x = pool_alloc(p, 4);` becomes
    an `int32_t_claim_uninit` on the returned bytes, exactly like `xmalloc`.
    Relatedly, the guard that refused a block-returning call inside a branch now
    reads `in_branch && !tail_branch`, matching the three allocation sites: the
    code after an early `return` is a continuation, not a fork.

    In the contract, `pool_free` has to get all of the storage back, so the
    invariant counts what has come home:

    ```
    let returned ([@@@mkey] a: ptr) (r: SZ.t) : slprop =
      exists* rs. mem_pts_to a 1.0R rs ** pure (len rs == SZ.v r)

    unfold let pool_inv (a: ptr) (b r e: SZ.t) : slprop =
      exists* (sz: SZ.t) (bs: bytes).
        size_t_pts_to (a +! offsetof_begin) 1.0R b **
        size_t_pts_to (a +! offsetof_end) 1.0R e **
        struct_pool_padding a 1.0R **
        returned (a +! offsetof_data) r **
        mem_pts_to ((a +! offsetof_data) +! b) 1.0R bs **
        freeable a sz ** pure (...)
    ```

    The first `r` bytes belong to the pool again, the bytes from `r` up to `b`
    are out with whoever holds them, and the bytes from `b` on were never given
    to anyone. A ghost `pool_return a r n` moves one chunk from the second
    range to the first with a single `mem_join`, and `pool_free` requires
    `pool_inv p b b e` — a pool that owns all of its storage again, which
    nothing short of every chunk coming back can establish.

    `returned` is a plain `let`, not an `unfold let`, on purpose. Written
    inline, `r` would be tied to the state only by a `pure` equation over an
    existential `rs`, and a `pure` fact is not something the matcher in Pulse
    can solve an implicit from: the caller would have to pass every ghost index
    by hand, which it cannot. Behind an opaque slprop keyed on the address, `r`
    is an argument, and unification finds it. The same reasoning turned the
    capacity index from a `nat` into the `size_t` that `end` holds. **The rule
    is: a ghost index a caller must infer has to appear in an argument position
    of a slprop, never only in a `pure`.**

    One rough edge is left. `pool_new` writes its own `unless_null` in its
    `_ensures`, and the emitter only knows how to spend a guard it wrote
    itself, so `example` eliminates it with two `_ghost_stmt`s — one per arm of
    the null test. Teaching the emitter to recognise a hand-written
    `unless_null` in a spliced postcondition would remove them.

    `test/pool_flex` now verifies the whole program, `example` included, with
    no admits and no dropped clauses, and its body is the C transliterated:
    two calls, two claims, three writes, one read, and the ghost hand-backs.

    Alignment is still not modelled: a byte is a value and a provenance, and
    `struct_S_alignof` is emitted but appears in no ownership predicate. So the
    `long *y = pool_alloc(p, sizeof(long))` of the example, which lands four
    bytes into the tail and is therefore misaligned on every target where
    `_Alignof(long)` is 8, verifies happily. Neither that nor a misaligned
    `int` would be caught. Making `T_pts_to` carry `aligned a T_alignof` and
    making every `T_claim` demand it is the next piece of the model.

    The census is 1104 specifications, 1082 with bodies, 0 admitted, 22
    external, 0 skipped.

16. **Alignment, and a pool that honours it.** The misaligned `long` above is
    now rejected. `aligned a n` is a pure prop in `Pulse.Lib.C.Palow.Ptr` —
    `SZ.v n > 0 /\ addr_of a % SZ.v n == 0` — with `aligned_add` to step to a
    field or an element and `aligned_divides` to weaken what `malloc` gives to
    what a type needs. Allocation promises `aligned a max_align`, every typed
    points-to carries the alignment of its type, and every way into typed
    ownership from bytes demands it. The byte layer is untouched, on purpose:
    bytes have alignment one, and a range that arrives by being copied has no
    alignment until someone proves it, which is exactly the obligation ISO C
    puts on a punning cast. See "Alignment" above for the design.

    Three things in the emitter were not obvious in advance.

    A generated **struct** does *not* carry `aligned a struct_S_alignof` in its
    `pts_to`: that predicate is a conjunction of field points-to which each
    already carry their own field's alignment, so adding it would be redundant.
    Instead each struct gets a `struct_S_field_aligned` lemma, proved by `()`,
    and only the byte-facing entry points ask for the struct's alignment. A
    generated **union** is the other way round, because its `pts_to` is stated
    directly over `mem_pts_to`; there the conjunct is in the predicate, and the
    residue `union_U_rest_f` carries it while a member is focused so that
    `unfocus` can hand it back without its caller having to.

    Wide structs needed two more things. Their reveal proofs carry a
    representation, a length *and* an alignment hypothesis per field, and the
    69-field `dpe` struct and `intrusive_list`'s `item3` started timing out on
    facts as small as `1 + 7 == 8`. Generated modules now `#set-options
    "--z3rlimit 40"`, which costs nothing on the proofs that already went
    through — rlimit is a cap, not a budget that gets spent. And the
    divisibility inside `aligned` is `opaque_to_smt`, because sixty-nine live
    `addr_of a % k == 0` facts are sixty-nine pieces of nonlinear arithmetic in
    every query. The price of the opacity is that nothing about alignment is
    automatic any more: `struct_S_field_aligned` is a list of `aligned_field`
    calls rather than `()`, `struct_S_claim_uninit` proves each field's
    alignment immediately before claiming it, and a shim that steps a pointer
    calls `aligned_add`. See "Alignment is cheap except on wide structs" for
    what all of that is worth: 13% more CPU over the suite, 65% more wall time,
    almost all of it in that one struct.

    `test/pool_flex` rounds its cursor up to `max_align`, so `long *y` lands at
    `data + 16` rather than `data + 4`, and the client returns 16 bytes per
    chunk instead of 4 and 8. Rounding up is written with addition and
    remainder rather than a division and a multiplication, because no
    multiplication operator is in scope in a generated module.

    `test/misaligned` is the first **negative** test: a `should-fail` file next
    to `palow-only` says verification must fail, and names the strings that
    have to appear in the output so that the test cannot pass by failing for
    the wrong reason.

    The census is unchanged at 1104 specifications, 1082 with bodies, 0
    admitted, 22 external, 0 skipped — so nothing was weakened to pay for this.

17. **Effective types get descriptors the emitter can write.** The `ctype`
    vocabulary of milestone 8 was a closed enumeration with one constructor per
    C type used in the model — fine for proving the rules, impossible for a
    code generator to extend. It is now a tree: a struct or union descriptor
    carries its tag, its size, and its members with their offsets, so
    `access_ok` is stated once and instantiated per translated type rather than
    extended per translated type. Two theorems were added to pin down what the
    tag is for: a struct member is readable at its own offset, and a struct is
    not compatible with a union of the same layout.

    Every scalar in the model has a descriptor, and the emitter writes one per
    generated struct and union, composed out of its members'. `int8_t` and
    `uint8_t` share `TScalar SChar`, because they are character types and may
    alias anything; a flexible array member is omitted from its struct's
    descriptor, because it has no size and so is not part of the type.

    Enforcement is still off — the descriptors are emitted but nothing consumes
    them yet — so this milestone changed no proof and cost nothing: the census
    stays at 1104 specifications, 1082 with bodies, 0 admitted, 22 external, 0
    skipped. What turning it on will cost is written up under "Effective
    types".

18. **Two holes in the effective-type design, closed.** Both were found by
    reading the design rather than by a failing proof, and both are worth
    recording because the mistakes are natural ones.

    *An index you can forget is an index you can forge.* Layer 0 related its
    indexed and index-free points-to predicates by a `mem_recall`/`mem_forget`
    ghost pair. Between two independent abstract predicates that is not hiding
    an index, it is erasing one: forget and recall, and the index that comes
    back is unconstrained — `fixed` included, so a declared object could have
    been laundered into allocated storage and retyped. The pair is replaced by
    an slprop *equality*, `mem_pts_to_at_eq`, plus `mem_pts_to_at_injective`
    saying the bytes at an address determine their index. An equality does not
    let the two sides drift apart. (The obvious encoding — make `mem_pts_to` a
    `let` over the indexed one — is sound and rebuilt the model cleanly, but
    `[@@@mkey]` does not work on a `let` binder, and the resulting
    unification-instead-of-matching timed `test/fnptr_slprop_spec` out on
    `slice b 0 16 == b`. The equality keeps the matcher untouched.)

    *A per-byte index must not be per-byte in its effects.* If a store at type
    `u` relabelled every byte it covered, then writing a `uint32_t` through one
    member of an allocated `struct T` would turn those four bytes into a
    standalone `uint32_t` object and destroy the enclosing struct — not what C
    says, and fatal for the field-at-a-time reasoning the rest of Palow is
    built on. `store_entry` now relabels a byte only when its current type does
    *not* already license the store, which is the case 6.5p6 is actually about.
    Three new theorems pin the behaviour down: a member store leaves the object
    alone, a whole-object store over allocated storage does retype it, and a
    declared object is never retyped. Laundering a `struct T` permission into a
    `struct S` one is still possible — but only by storing a whole `struct S`,
    which needs full permission over all the bytes at once, because no partial
    relabelling produces `read_ok` at the new type.

    `access_ok` became a `bool` to serve as the test in that `if`, which is the
    better choice regardless: descriptors are closed terms, so every instance
    computes rather than asking the solver to reason about the recursion.

    Enforcement is still off, so again nothing was weakened: 1104
    specifications, 1082 with bodies, 0 admitted, 22 external, 0 skipped.

19. **The index does not have to be threaded.** Two questions about the
    effective-type design needed answers before enforcement could be costed:
    if the index sits behind an existential, what is being enforced — and if it
    does not, does it have to be threaded through every aggregate predicate?

    The existentials do different jobs. `mem_pts_to_at_eq` makes the index
    unforgeable and lets type-agnostic code stay on `mem_pts_to`; it enforces
    nothing by itself. Enforcement is the `read_ok e t_ctype` invariant of the
    *typed* predicates, which an existential does not weaken, because those
    predicates are abstract and the only way to get one is through a rule that
    establishes it.

    Threading turns on `access_ok_trans`, now proved: `access_ok` composes, so
    an index that licenses a read at `s` licenses a read of `s`'s member at
    that member's offset (`read_ok_slice`). A struct's bytes are labelled with
    the struct's type, and composition is what turns "these bytes hold a
    `struct S`" into "these four may be read as a `uint32_t`". Field claims are
    therefore justified from the enclosing object's index, and no aggregate
    predicate and no focus lemma has to carry one.

    Proving it required tightening `access_ok`: an access has to *fit* inside
    the object it is an access to. Without the bound the character rule
    licensed a byte access at any offset at all, including outside the object,
    and composition failed — the bound was simply missing.

    The converse does not hold. `fields_dont_make_a_struct` exhibits two
    standalone `uint32_t` objects that each license a `uint32_t` read, occupy
    exactly the bytes of a `struct T { uint32_t y, z; }`, and are not one. So
    the index cannot be dropped at the aggregate boundary and rebuilt from the
    fields: it has to be named at the bytes-to-object boundary — `t_conceal`,
    `struct_S_claim_uninit`, `_claim_*_flex`, `_of_elem` — and nowhere else.
    That is the same small set of entry points that already carries
    `aligned a struct_S_alignof`, and for the same reason.

    Still no enforcement, so still nothing weakened: 1104 specifications, 1082
    with bodies, 0 admitted, 22 external, 0 skipped.

20. **Done: `main` merged, and the five things it caught.** Thirty-three
    commits of `main` landed on the branch. Most merged cleanly; what is worth
    recording is that the new tests `main` brought with it were the first
    exercise Palow had of five separate things, and three of them were real
    bugs rather than missing features.

    - **Condition borrows escaped into a branch.** `if (t->entries[i].key ==
      key)` focuses an array element to evaluate the condition, and the
      emitter queued the matching unfocus rather than emitting it. The queue
      was then drained by the first statement of the *then* arm — inside one
      side of a join whose other side never borrowed — and an arm that reached
      the same object again focused what was already focused. The condition
      belongs to the `if`, not to an arm, so it is now drained before either
      arm runs. This was a soundness-shaped bug in the sense that mattered:
      perfectly ordinary C did not translate.
    - **`Nsz` is only syntax below 2^16.** A struct holding a 64KiB buffer has
      a `sizeof`, offsets and element counts past that bound, and F* rejects
      the literal outright. Which literal is too large is a property of the
      notation rather than of the quantity, and the emitter writes `Nsz` from
      a couple of dozen places, so the finished module text is rewritten once
      (`widen_sizet_literals`) instead of each site being taught the bound.
    - **A read-only borrow could not be given back.** `array_unfocus` names
      the *updated* sequence, and `s[i] <- s[i]` is `s` only extensionally —
      the one thing slprop matching cannot bridge. One `Seq.lemma_eq_elim`
      under a pattern specific enough to cost nothing elsewhere.
    - **Integer-to-pointer casts.** These now translate, to PNVI's *invalid*
      pointer: the address asked for and the empty provenance. It needs no
      axiom, because `null` already has address 0 and empty provenance and
      `( +! )` preserves provenance, so it is `null +! n` — which is `null`
      exactly when `n` is zero, as C says of a cast of the constant zero. The
      usable round trip stays where it was, behind `exposed` and
      `in_footprint`.
    - **`unsigned char` to `size_t`.** There is no `sizet_of_uint8`; the value
      widens first, which is exact and is what C's integer promotions do
      anyway.

    One gap is left and is recorded under "Known deviations": a struct with no
    members, and a struct that embeds one. `test/empty_struct` carries a new
    `old-only` marker, the mirror of `palow-only` — a test of something the
    old model covers and Palow does not yet, which should be a shrinking set.
    (Milestone 21 closes it and removes the marker.)

    Census: 1169 specifications, 1140 with bodies, 1 admitted, 28 external,
    2 skipped. The three gaps are all the one empty-struct deviation. The
    census itself now passes a test's `extra_opts` and runs from the test's own
    directory, which it has to do for a test whose C needs its own `-D` and
    `-I` to compile at all.

21. **Objects of size zero.** `struct empty { };` is a GNU extension that both
    GCC and Clang accept and that turns up in real headers, so it has to be
    translated rather than skipped. It is the one place where a byte-level
    model is harder than a field-wise one: the object owns no bytes, so a
    points-to built out of `mem_pts_to` has nothing to be built from, and when
    such a member is embedded it shares its offset with whatever follows it, so
    the object no longer tiles into disjoint pieces that `mem_split` can carve.

    The resolution is one equation in layer 0:

    ```
    val mem_pts_to_empty (a: ptr) (p: perm) (b: bytes)
      : Lemma (requires len b == 0) (ensures mem_pts_to a p b == emp)
    ```

    It is sound because every other axiom in that file that says something
    about an address — `mem_pts_to_not_null`, `mem_pts_to_perm_bound`,
    `mem_pts_to_disjoint` — is already guarded by `len b > 0`, and the one that
    is not, `mem_pts_to_fits`, says nothing new at length zero because
    `Ptr.addr_bound` already puts every address below `Target.addr_limit`. In other
    words, the guards that were written to let `malloc(0)` return a
    non-dereferenceable pointer are exactly the guards that make a zero-length
    range the unit of the heap. `Pulse.Lib.C.Palow.Empty` packages the two
    directions as `mem_pts_to_nil` and `drop_mem_pts_to_nil` so that generated
    code calls a ghost step instead of rewriting with an slprop equality; the
    range is an explicit argument of `mem_pts_to_nil`, because its caller is a
    `_conceal` that already knows which empty slice of the enclosing object it
    means and an existential there would not match.

    With that, nothing else about empty structs is special-cased in the model.
    In the emitter there are two changes:

    - A zero-size member is **not a region**. Regions tile an object and are
      carved apart by `mem_split`; a zero-length piece shares its offset with
      its successor, so including it would make the split sequence ambiguous —
      and, concretely, `struct wrapper { struct empty e; int x; }` would try to
      split at offset 0 twice. Instead such a member's points-to is conjured
      where it stands and discarded where it is given up: `mem_pts_to_nil`
      before `_conceal` and before `_claim_uninit`, `drop_mem_pts_to_nil`
      after `_reveal` and after `_reveal_uninit`. The range has to be named at
      those four points, because the enclosing object's own range is in the
      context at the same address.
    - A struct with *no* members gets one explicit zero-length gap, so that
      `_padding` is a real `mem_pts_to` and every existing loop over regions
      generates its byte view unchanged rather than needing a degenerate copy.
      The record itself gets a `pal_empty_struct_placeholder: unit` field —
      the same name the old emitter uses — because F\* has no empty record,
      and every literal site goes through one `record_fields` helper so that
      the declaration and the uses cannot drift apart.

    A zero-*length array* member -- `int values[0];`, which is how the same
    idiom is spelled portably -- falls out of the same treatment, and a struct
    that has nothing but those is the case that needs the explicit gap.

    `test/empty_struct`'s `old-only` marker is gone and `get_x` has a body.
    Census: 1169 specifications, 1141 with bodies, 0 admitted, 28 external,
    0 skipped -- the first time Palow has no gaps at all.

22. **Pointer arithmetic and pointer casts, from porting linux-pal.** Kernel
    code computes MMIO register addresses as `base + OFFSET` on a `void *`
    (#352), names layout with `offsetof` as a value (#351), and reads a
    register as `*(u32 *)(base + OFFSET)`. Each of the three had its own gap.

    - `offsetof(T, designator)` is a constant clang has already computed from
      the same layout the `struct_T_offsetof_f` constants come from, so it is
      emitted as that `SizeT` literal.
    - Elab typed pointer arithmetic only on `_array` pointers, and reported
      the rest as an error that the passes after it then tripped over. Any
      object pointer now takes `± integer` (the integer cast to `size_t`), and
      `void *` steps by one byte, GNU C's `sizeof(void) == 1`. A local bound
      to `base + i` of a `void *` is a pointer value, not an alias of
      `base[i]`: there is no `void` element for it to name.
    - The frontend dropped every pointer bitcast, so `*(uint32_t *)base` read
      whatever `base` pointed at -- a `void`, or a single byte -- and then
      converted the value. A cast to a different object pointer type is now
      kept; it is the identity on `ptr`, but it decides the type a
      dereference reads at.
    - A contract can state pointer arithmetic: `p + i` is `( +! )`, and
      `p - i` is the total `( -? )`, since a clause is typed with nothing in
      scope to discharge `( -! )`'s side condition. The new
      `sub_eq_sub_wrap` lemma identifies the two wherever `( -! )` is defined.
      An antiquotation `$(base + 0x10)` is the same term, so ownership of an
      MMIO register is stated in Pulse as `uint32_t_pts_to $(base + 0x10) ..`.
      In a body, `p ± i` with both fixed for the call is as stable as `p`
      itself, so dereferencing it is left to slprop matching like any other
      fixed function of the parameters.

23. **The old model is gone.** Palow is the only memory model PAL emits.
    `src/pass/emit.rs` and `--old-model` are deleted, and so is everything
    that existed to keep the two side by side: the suite's second pass
    (`MODEL=old`, `out_old/`), the `palow-only` markers, the `helpers_old/`
    copies of test helpers, the inert `palow-old-annotations` and
    `palow-model-specific` markers, and the `#ifndef PALOW` halves of the
    tests, which were resolved with `unifdef -DPALOW`. `pal` still defines
    `PALOW`, so sources outside this repository that test it keep working.
    The Pulse library keeps only what generated code and the Palow modules
    use: `Pulse.Lib.C.Palow.*`, the `Pulse.Lib.C.UInt*` arithmetic helpers,
    `Pulse.Lib.C.Casts.Bool` and `Pulse.Lib.C.Inhabited`; `Ref`, `Array`,
    `CoreRef`, `FuncPtr`, `MaybeUninit` and the rest of the old vocabulary are
    deleted, as are `doc/structs.md` and `doc/arrays.md`, which described it.

24. **`__builtin_bswap64`, and calls through a refined field.** The builtin
    had a primitive (`prims.rs`) but no Palow translation, and a
    specification could not name it at all. Each primitive now records the
    builtin it stands for and the Pulse definition behind it; the spec parser
    maps the builtin's name to the primitive, and the emitter writes a call as
    an application of `Pulse.Lib.C.UInt64.bswap64` in bodies, contracts and
    ghost code alike. Unfolding the definition does not help Z3, so the
    library proves `bswap64_involutive` (an `SMTPat`) by restating it over
    `FStar.UInt.uint_t 64` and handing that to the bit-vector tactic.
    `test/bswap64` uses it in code, contracts and assertions.

    A field-level `_refine((_slprop) ...)` on a function-pointer field was
    already stated in the contract of every parameter that is, or points at,
    the struct -- and recorded in a set that nothing read. So a body could not
    call through `p->m` even though the contract handed it the `is_valid`.
    That set now reaches the body, and such a call goes through `call_div` on
    a load of the field, as for a table returned by a call. The witness guess
    for a call through a field also counts the deep half of a struct with
    owned pointer fields, which a known target's wrapper has as a component of
    its own. `test/fnptr_spec`'s `ops_mixed` now names
    `Pulse.Lib.C.Palow.FnPtr`, and gained `call_via`, `make_ops` and
    `call_via_made` to exercise both ends.

25. **`_plain` on a value.** `_plain` was only read on pointers. On a scalar
    it was worse than ignored: `int_module` looked through typedefs but not
    annotations, so a contract compared `UInt64.v ret` with a bare
    `var_x`. It now `peel`s. On a struct passed by value, `_plain` now
    says what it says on a pointer -- the function takes the bare value --
    so the contract drops the struct's `_own`, its struct- and typedef-level
    `_refine`s and its fields' `_refine`s, keeping only refinements written
    on the parameter itself, above the `_plain`. A pure field refinement is
    still part of the record type (`fld_f: v:t{p v}`), so the value
    satisfies it regardless; what goes away is the contract-level clause,
    which matters for slprop refinements such as `is_valid`.

    Writing the test for that found that an slprop field refinement on a
    struct passed by value was required but never ensured, so a callee that
    did not use it was left holding it. Like a refinement on a scalar, it is
    now stated at both ends unless the parameter is `_consumes`.
    `test/plain_value` and `test/fnptr_spec`'s `ignore_ops`/`pass_ops`
    cover both.

26. **Conditional expressions (#350).** `c ? a : b` in a body was not
    translated at all. When neither arm needs a statement it is F*'s
    `if c then a else b`. When one does -- a read, a call -- each arm's
    statements go inside its own branch of a Pulse `let t : T = if (c) {...}
    else {...}`, so the arm not taken is not evaluated: `n > 0 ? a[n - 1] : 0`
    must not read when `n` is zero. An arm may not change which slots are
    initialised or which blocks are live, since the other arm would then leave
    a different state behind.

    `&&` and `||` had the same problem in a milder form: the right side was
    evaluated unconditionally, so `n > 0 && a[n - 1] == 0` failed to verify.
    A right side that needs statements now goes in its own arm the same way.

    An arm whose only statements are loads of whole objects stays eager: a
    load needs only ownership the frame already has, and putting it in a
    Pulse `if` makes every later value a `match` on the condition. The
    `hit || scrut == K` a `switch` lowers to is the case that showed it.
    Inside `inline` (loop guards, specifications) every arm stays a value.

    elab used to lower every `x = c ? a : b` to an `if` with a store in each
    arm. For a number that is worse than the value: Pulse joins the two
    stores, and when one arm's value comes from a call it cannot (the join is
    a `match` on the condition, with the call's result under an
    existential). The emitter now keeps the lowering for non-numeric targets
    only -- a pointer, whose target it tracks, above all -- and a number is
    bound once and stored once. `return c ? a : b` is still lowered, since
    a return has no join. `test/cond_expr` covers all of these.

27. **Dereferencing a `_nullable` parameter.** Palow kept a
    nullable parameter out of the body's grants entirely, so every read
    through one was refused, even under `if (p)`. A null test on such a
    parameter now opens the guard on the side where the pointer is not null:
    the arm starts with `elim_unless_null var_p (T_pts_to var_p perm _)`,
    the parameter counts as granted inside it, and an arm that falls through
    ends with `intro_unless_null`, so both arms of the `if` leave the same
    `unless_null` behind. This covers statement `if`s, early returns,
    `?:`, and the right side of `p && ...` and `p == NULL || ...`.

    At a `return` no explicit intro is emitted: `intro_unless_null` is a
    `pulse_intro`, so Pulse restores the guard while checking the
    postcondition. An explicit step there would follow whatever `if` ends
    the function, and Pulse would then have to join that `if` on its own --
    which fails as soon as one arm's value comes from a call (`if (*p < 100)
    bump(p);`), the same join problem as in entry 26.

    The payload is the points-to with its value left as `_`; a parameter
    whose guard also encloses an ownership or pointee-type `_refine` is not
    opened, since the payload would have to restate it. A pure refinement on
    the pointer parameter is instead stated as an implication outside the
    ownership guard and does not prevent opening it. Ordinary function
    contracts still cannot mention `*p`; a guarded parameter refinement uses
    `*this`. `test/nullable_deref` and `test/nullable_refine` cover these.

    An addressable parameter's null test reads its current pointer and checks
    equality with the incoming address before using the guard stated at that
    address. Reassignment is not silently ignored.
    `test/nullable_param_rebind_test` rejects a false result contract that
    would hold if a test after `p = NULL` tested the incoming non-null pointer.

28. **`~` on a signed operand** (#349). The body translation of `~` only
    knew unsigned widths; a signed operand (including the `int` that
    `~FLAG_X` promotes to) is now translated too. Entry 33 changed both
    forms to arithmetic, so SMT can reason about the result.
    `test/bitnot_signed` covers `x &= ~FLAG` and `x = ~x`.

29. **Arbitrary variadic arguments** (#354). A variadic argument was
    only accepted if it was inert (a local, a constant). Since Palow drops
    variadic arguments at the call, the frontend now hoists each one that
    is evaluated unconditionally into `let __pal_vararg_N = arg;` ahead of
    the statement: a field read, arithmetic, or a call, with its proof
    obligations (overflow, liveness, preconditions) checked as usual. A
    comma operator hoists only its left side; its right side is a
    statement of its own. Arguments that are evaluated conditionally (in a
    `?:` arm or behind `&&`) are still refused. `test/variadic_args` covers
    these. `_pure` on a variadic function is refused (#666): with the
    arguments dropped, calls that differ only in them would be equal.
    A dropped pointer to non-`const` storage is refused if the callee may
    write through it (#708), since the caller would keep the old value. As
    for a `void *` (item 117), a contract settles it; so does a body with no
    `va_start`, or a literal `printf` format with no `%n`. The `printf`
    family is known by name, since the frontend runs with `-fno-builtin` and
    clang then gives it no `format` attribute (`variadic_write`,
    `variadic_write_diag`).

30. **Loops in functions with `_out` parameters** (#347). `loop_` used to
    refuse any loop in such a function. A single, non-struct `_out` is now
    handled like an owned pointee: once written, `*p` may be read, and a
    loop that touches it restates it in its invariant with a binder of its
    own. A loop that leaves it alone needs nothing, written or not, since
    Pulse's frame carries it. A loop that touches one not yet written is
    refused, since the invariant would have to say that the storage may or
    may not hold a value. Entry 34 extends this to struct and array `_out`
    parameters. `test/out_loop` covers these.

31. **Field addresses as call arguments** (#348). `f(&s->a)` passed the
    field's address without opening `*s`, so the callee's points-to was
    never found unless the parameter was `_out`, and two `_out` fields of
    one object failed: the first focus leaves a hole, and the second focus
    needs the whole object. `field_args` now groups a call's field-address
    arguments by the object they belong to. A lone field is focused for the
    statement. Two or more are handled by `scatter` on the object, a
    `forget` on each `_out` field, the call, and then `gather`. A
    local that holds no value yet keeps the field-by-field fill it already
    had. `test/out_field` covers `_out` and borrowing parameters, a nested
    struct, and a local.

32. **Packed structs** (#353). A field's points-to states that the field is
    aligned, which a packed struct's alignment of 1 cannot supply, so the
    generated `field_aligned` lemma failed. When every field of a struct
    sits at an offset that its own alignment divides, and the size is a
    multiple of the largest of those alignments, the struct is now given that
    alignment in `struct_<T>_alignof`. This asks more of whoever claims the
    storage than C does, and never less, so it is sound. C's value is still
    what `_Alignof` evaluates to (`c_alignof`). The same rule covers a
    struct that only contains a packed one. Any other packed layout is
    skipped with the misaligned field named, since Palow has no unaligned
    accesses. `test/packed_struct` covers these. *Superseded by entry 35:
    the struct now keeps C's alignment.*

33. **Operators in contracts.** `~`, `&`, `|`, `^`, `<<`, `>>`, `/`
    and `%` now translate in contracts as well as in bodies.
    - `~x` is written arithmetically in both places: `-1 - x` for signed
      types and `MAX - x` for unsigned ones. SMT knows nothing about
      `lognot`, but it can do arithmetic.
    - A contract literal is a spec int, so `x & ~4` reaches the emitter as
      a bitwise expression lifted to `_specint`. Such an expression is
      lowered back to the machine type of its operands, promoted to at
      least `int` as C does. Its literals become machine literals: wrapped
      for unsigned types, range-checked for signed ones. A machine cast
      around it stays a real conversion, so
      `return == (uint8_t)(x & ~4)` means what C means.
    - Each partial operator states its definedness as a conjunct next to
      the claim:
      - `/` and `%` need a non-zero divisor, and on signed types a
        quotient in range (`INT_MIN / -1`).
      - A signed `<<` needs a non-negative operand whose product with
        `2^s` fits.
      - In a body these are checked at the operation. `/` and `%` are
        therefore refused in a body whose contract did not translate.
    - The `*` overflow guards for signed and `size_t` multiplication were
      spelled `` `op_Multiply` ``, which does not resolve. They now use
      `*`.
    - Limit: SMT still knows nothing about `logand`, `logor` and
      `logxor`. `x & 0xff <= 255` and commutativity therefore need a
      lemma.

    `test/contract_ops` covers these.

    Definedness also follows evaluation: the right side of `&&`, `||`,
    and implication, and each arm of `?:`, needs its guards only on the
    path that evaluates it. Hoisting `x != 0` out of `x == 0 || y / x == 0`
    incorrectly strengthens the contract, even making a valid external
    contract contradictory at zero. Guards remain separate from the
    proposition as well as available inside its guarded terms, so negating
    a condition cannot hide an evaluated division by zero.
    `contract_guard_extern` rejects the former false proof, and
    `contract_guard_negation` rejects the undefined call under negation.

34. **Struct and array `_out` parameters in loops.** Loops are no longer
    refused in a function with such a parameter.
    - A struct `_out` is the slot `*p`. Once it is written, a loop that
      touches it restates it in the invariant like any other slot, and the
      author's clauses read it as `p->x`. A loop that writes it for the
      first time is refused, as for a local the loop may leave unwritten.
    - An `_out` array is restated in the invariant by its `option` view,
      with its length tied to the caller's. A clause that reads a cell,
      such as `a[j] == 0`, also claims that the cell holds a value: the
      comparison becomes `Some? c /\ Some?.v c == 0`. So an invariant
      over the prefix written so far, together with the exit condition,
      proves that every cell holds a value when the function returns.
    - Library changes:
      - `array_somes` now also accepts that every cell holds a value stated
        over `size_t` indices. That is what an invariant over `size_t j`
        says, and Z3 cannot instantiate it at a `nat`. The bridge is that
        an owned array's length fits in a `size_t` (`array_length_fits`).
      - `array_somes` now also states each cell's value with a pattern on
        `Seq.index vs i`. Before, a postcondition about an `_out` array's
        values (`_ensures(a[0] == 7)`) failed even without a loop.

    `test/out_aggr_loop` covers these.

35. **Unaligned fields of packed structs** (#353). Entry 32 raised a packed
    struct's alignment to its fields', which asked more than C does. A
    `uint8_t` buffer holding such a header at an odd offset could not be
    used. Now the struct keeps C's alignment, and alignment is arithmetic:
    a field is aligned when its type's alignment divides both the struct's
    alignment and the field's offset.
    - A misaligned scalar or pointer field is owned by
      `elem_pts_to T_repr`, which is `T_pts_to` without the alignment
      conjunct. Its storage view is `bytes_uninit a (SizeT.v T_sizeof)`.
      `field_aligned` lists only the aligned fields.
    - New library module `Pulse.Lib.C.Palow.Unaligned`: for each scalar
      type and `ptr`, `T_read_u`, `T_write_u`, `T_write_uninit_u` and
      `T_forget_u`. Each one copies through an aligned stack temporary
      with `memcpy`, which is what a compiler emits for such an access.
      They are proved from existing operations, so nothing new is trusted.
    - Field reads and writes, field-by-field initialisation, `malloc`ed
      objects, whole-struct copies, the byte-level view (array elements),
      and nested packed structs all work through these.
    - Handing a misaligned field's address to a callee (`f(&m->b)`, or as
      an `_out` argument) is refused: the callee would get a typed
      points-to, which states alignment, and C says using such a pointer is
      undefined (C11 6.3.2.3p7).
    - Still skipped: a misaligned array or nested-struct field, and
      bit-fields in a packed struct.

    `test/packed_unaligned` and `test/packed_struct` cover these.

36. **`$witness` at a direct call** (#356). A `_ghost_arg` appears only in
    `pure`s, so Pulse cannot infer it from the ownership handed over, and
    there was no way to supply one at a direct call: a `$witness` was
    honoured only before an indirect call, and before a direct one it was
    silently left pending. Now a direct call takes it. The witness is the
    erased tuple of the callee's `_ghost_arg`s, in declaration order (a
    single value for one, a pair for two, an `n`-tuple for more). The
    call writes `#_` for every other implicit, which are
    still inferred, and the projected witness at each ghost argument's
    position. A `$witness` before a call to a function with no ghost
    arguments is an error rather than being ignored. `test/ghost_arg_direct`
    covers this.
37. **Subscripts of a global array of structs** (#358). A `_pure` array
    global with a literal initialiser is published as a sequence constant,
    and a subscript of one with a symbolic index already read as `Seq.index`
    of it -- but only as the whole expression. `table[j].offset` stopped at
    the member access and fell through to the array-parameter path. The
    body's by-value projections (`value_read`) now treat such a global as a
    value root, so `table[j].offset`, `entries[i].range.hi` and
    `entries[i].tag[k]` become `Seq.index` followed by field projections.
    Contracts had the same gap even for scalar tables (`scalars[i]` was
    "`*scalars` in a contract"); there the subscript is now `Seq.index` of
    the constant, guarded by its length. `test/global_struct_table` covers
    this.
38. **A field reached by byte offset** (#358). `(T *)((char *)q + off)`
    where `q` points at a struct -- directly, or through a local bound once
    to `(void *)q` -- points at whichever field of type `T` sits at byte
    offset `off`, nested structs included. The IFB driver reads its counters
    this way, with the offsets taken from a constant descriptor table, and
    hands the pointer to `u64_stats_read`. A constant offset names one field,
    and the pointer is `&q->f`. A computed one becomes a case split over the
    offsets of the fields of type `T`, after
    `assert (pure (off == K1 \/ ... \/ off == Kn))`. That assertion is C's own
    requirement that the pointer lands on an object of type `T`, so an offset
    the solver cannot place on a field is refused. Where the pointer only
    feeds a value (a `return`, or an assignment's right side), only that
    value is split, as `off == K1 ? v1 : ...`, so the arms change nothing
    but the field they read. A write or a bare call splits the whole
    statement. Pulse joins nested arms only if each condition is a name, so
    a conditional expression whose arms need statements, and an `if` whose
    arm is another `if`, now bind a compound condition first.
    `test/offset_table_read` covers reads, a call, a write, a constant offset
    and nested fields.
39. **A loop condition that reads through a focus** (#359). `i < d->n`
    needs `d->n` focused, read and unfocused -- statements, which a guard
    built as a pure term could not hold, so the loop was refused. Pulse's
    `while` guard is itself a block, so those statements now go inside it
    and run again on every iteration, as C's condition does: a body that
    changes `d->n` is seen by the next test. Such a guard is emitted as an
    ordinary value, so `&&` and `||` keep their short circuit --
    `i < r->count && r->data[i] != 0` reads the element only when `i` is in
    bounds. `test/loop_cond_field` covers both, and a body that shrinks the
    bound.
40. **A pointer into a constant table** (#360). Since #358 a path into a
    published array global reads as `Seq.index` and projections, and that
    was also what `table[j].name` became where the field decays to a
    pointer -- the array's value where the callee wanted an address. Such a
    path now has the address it denotes, `addr_var_table +!
    elem_off_var_table j +! offsetof`, with `elem_off_var_table` assumed
    alongside the table, as its address is. Where the pointer has to carry
    ownership -- `&table[j]`, `&table[j].offset`, a decayed field handed to a
    callee -- the entry's read share is acquired for the statement with an
    assumed `acquire_elem_var_table j` and dropped after with
    `release_elem_var_table j`. That is the trust `acquire_var_*` and
    `acquire_literal_*` already ask for: one fact about static, immutable
    storage. A variadic argument takes only the address. Separately, an
    array field decayed into a pointer parameter that is not `_array` --
    `use_name(d->name)` for any owned `d` -- now focuses its first element,
    which is all a one-object pointer owns. `test/global_table_array_field`
    covers these cases.
41. **Unions of structs, used the way C code uses them.** A union whose
    members are structs already had a type, but most of what C does with one
    was refused. Four gaps are closed:
    - A struct with a fixed-size array field now has a byte-level view
      (`_repr`, `_reveal`, `_conceal`), so it can be a union member or an
      array element. `array_repr` pins the field's length itself, so the
      field needs no `_repr_len` step. The view states the field with the
      opaque `array_repr_o` (opened only by `array_reveal_o` and
      `array_conceal_o`, which also give the length). Unfolded, its
      per-element quantifier made `_reveal` time out on a struct that has
      both a nested struct and an array. A zero-length array field still
      keeps the struct field-wise.
    - A write to a field of a struct arm (`u->s.f = v`) focuses the arm the
      way a read does. That arm has to be known live, from the contract or
      an earlier write, because the arm's other fields keep their values.
      The exception is a union that has never held a value, such as a fresh
      local. There nothing is given up, so the write does the `$activate`
      itself and the fields are filled one at a time.
    - `&u->s` passed to a function focuses the arm for the call: the live
      arm for an ordinary pointer, and fresh storage for an `_out` one, which
      the call then makes live. The emitter now forgets which arm is live
      after the arguments are set up rather than before, since they are
      evaluated before the call.
    - A contract that names `u->s.f` projects the arm's payload,
      `Union_U_s?.v`. F* types each clause on its own, so the clause carries
      its own `Union_U_s? u` guard, as an array subscript carries its bound.
    Nested unions, where an arm is itself a union of structs, work through
    the same steps. `test/union_struct_arms` covers all of these.
42. **Type punning on the bytes of the live member.** Before this, a read
    through a member that was not the live one worked only when it was a
    leading scalar of the live member's own type. Now any integer read or
    write `u->m.f`, `u->a[i]` (constant `i`) that lands inside the live
    member's integer bytes is translated. `Pulse.Lib.C.Palow.Pun` supplies
    the pieces:
    - `T_bytes` and `T_of_bytes` encode and decode every integer type.
    - `overlay` replaces a byte range.
    - `mem_carve` and `mem_uncarve` split off the accessed bytes.
    - `plain` is the fact that bytes carry no pointer provenance.
    For each access site the emitter writes a set of helpers named
    `pun_U_live_off_T`:
    - `_bytes` gives the accessed bytes as a function of the live member's
      value.
    - `_lemma` relates those bytes to the union's representation.
    - `_aligned` is a standalone alignment step, kept apart so that it does
      not time out in a big context.
    - `_read` covers loads. Writes also get `_upd`, a record or `Seq.upd`
      update of the live value, with `_wlemma` and `_write`.
    The live member stays live, and its value changes only in the leaves
    the written bytes overlap. That covers several things: the common
    initial sequence, a word that spans two fields, a byte inside a field,
    writes through a struct arm while an array arm is live, and
    signed/unsigned reinterpretation. The access is refused in these cases:
    - The bytes include a pointer, a float, a bool, or padding.
    - The access is misaligned or uses a variable index.
    - The live member is unknown.
    - It is a write at a fractional permission, or a write into a field
      with a refinement.
    - It is a whole-member access through another member, such as `&u->b`
      while `a` is live.
    The older `punned_field` path still handles same-type leading scalars of
    non-integer type. `test/union_pun_bytes` covers the new cases.

43. **A pointer field to a refined struct.** A field `T *it` whose `T` is a
    struct with a `_refine` was taken to carry that refinement itself:
    `refinements` looks through pointers, which is right for a parameter --
    a `T *` parameter owns the pointee, so its invariant belongs in the
    contract -- but a struct field of pointer type holds only an address.
    The clause, about `this.items` and `this.count` of the *pointee*, could
    not be said of the field, so the outer struct's contract was reported
    weakened, and every function taking the outer struct asked for the
    ownership of `.items` it had no way to state. Struct fields now go
    through `field_refinements`, which stops at a pointer. The pointee's
    invariant is still stated wherever the pointee is owned.
    `test/refine_through_pointer` covers a plain and a `_plain` pointer
    field, and a function that needs the invariant through a pointer.

44. **`memset` of a struct with a union field.** `memset(p, 0, sizeof *p)`
    on a struct is a store of the type's zero value, and `zero_value` had no
    case for a union, so the store was refused. All-zero bytes represent
    every member at once, but a union value has exactly one live member, so
    the zero value now makes the first named member live, at its own zero
    value -- what implicit initialization (C11 6.7.9p10) chooses, and what
    `zero_initializer` already did. Reading another member afterwards goes
    through the ordinary punning rules and is not made true by the zeros.
    `calloc` of such a type is unchanged: it needs a byte-level `_repr_zero`
    lemma, which unions do not have. `test/memset_union_field` zeroes a
    struct with a union, bit-fields and an array, directly and as a union
    arm; `test/memset_union_field_bad` claims the second member is live.

45. **Loops with their own `_requires` and `_ensures`.** The old model passed
    them to Pulse's `while`, where `requires` is the part of the invariant a
    `break` need not re-establish and `ensures` is what a `break` must
    establish instead; after the loop, either the condition is false and
    the `requires` holds, or the loop broke out with the `ensures`. Palow
    refused such a loop. Pulse's `requires` cannot name the invariant's
    binders, which is how Palow says everything about a local, so both are
    now stated in the invariant and told apart by a ghost flag that each
    `break` sets just before it leaves:
    `loop_requires_marker (broke == false) /\ (broke == false ==> R) /\
    (broke == true ==> E)`. Pulse replaces the marked conjunct by `True` in
    what a `break` has to prove, and the loop's `ensures` is the flag. A
    loop without a `_requires` keeps its `_ensures` as before: asserted after
    the loop, at every exit. `test/loop_requires` covers a search, a batch
    bounded through pointer parameters and a loop without a `break`;
    `test/loop_requires_bad` and `test/loop_ensures_break_bad` fail to
    re-establish the `_requires` and to establish the `_ensures` at a
    `break`.

46. **What a `_nullable` struct pointer reaches.** A non-null struct
    pointer parameter owns the struct and, through `<s>_own`, what its
    pointer fields reach. A `_nullable` one owned only the struct, so a
    `_refine` on the struct that spoke of an `_array` field's length could
    not be stated ("whose ownership the contract does not state"), and the
    iterator could not be handed to a callee that wanted it whole. The deep
    half now sits inside the same guard, at the value the guard's points-to
    is at: `unless_null p (s_pts_to p q v ** s_own v q o)`. A struct
    refinement that is only a proposition is stated as
    `not (is_null p) ==> R`, as a refinement on the parameter itself already
    was, so the arm of a null test that opens the guard has nothing else to
    open. That arm reads the array field and re-points the deep half after a
    write as for a granted pointer. `test/nullable_deep_own` reads, calls
    through and writes a nullable iterator; `test/nullable_deep_own_bad`
    reads one past the end its invariant allows.

47. **`_old` of a parameter inside a body.** A label's `_ensures` and an
    `_assert` are checked where they stand, and `_old` in them was refused
    outright. The common use there is `p == _old(p)`: the parameters still
    hold what the call passed. In a body `var_p` is that value throughout,
    because a parameter the body assigns to is given a slot of its own,
    so `_old(p)` is `var_p`. A local declared under the same name, which
    would break that, is now refused wherever it appears. `_old` of
    anything else, such as a pointee's entry value, remains refused.
    `test/label_old_param` uses it at a label and in `_assert`, including
    after the parameter is walked down by a loop;
    `test/label_old_param_bad` claims the walked parameter is unchanged;
    `test/label_old_param_shadowed` is the shadowing refusal.

48. **Taking back what was handed to an optional parameter.** A callee
    states a `_nullable` parameter's ownership as `unless_null p (..)` on
    both sides, which is right for it and wrong for a caller that knows
    which side of the test its own argument is on: until now a caller that
    supplied an optional output could not read what it had asked to be
    written, and one that declined it was left holding a guard over
    nothing. Both had to be spelled out with ghost steps. A call now does
    it: a `NULL` passed to a `_nullable _out` is followed by
    `elim_unless_null_null null _` (marked `allow_ambiguous`, since a call
    may decline several), and a supplied pointer whose ownership PAL
    emitted -- the address of a local, or a parameter the contract grants
    -- gets `T_pts_to[_uninit]_not_null p` before the call, while the
    resource is still in the open, and `elim_unless_null p _` after it.
    Which lemma follows from the callee's mode: an `_out` is handed
    storage, anything else an initialized object. The pointee is looked
    at through any refinement, `_plain` or `_nullable` wrapper. Struct
    types gain `<s>_pts_to_uninit_not_null`, and `uint32_t` and `ptr` the
    scalar ones they lacked; a struct's lemma goes through its field at
    offset zero, which may now itself be a struct that has one. A union,
    or a struct led by an array, has none, and its guard is left alone. A
    caller's own `_nullable` parameter is forwarded with its guard
    untouched, since the caller cannot say which way the test goes, and a
    `_plain` or hand-granted argument, an array, and a declined
    initialized input (whose value the guard would have to name; see entry
    49) are left to the author as before. `test/nullable_caller_transfer`
    supplies, declines and forwards optional outputs, including a local's
    address, supplies an initialized input and refined structs (one led by
    a nested struct), and declines an output beside a hand-managed array
    input.

49. **Declining an optional input, and supplying a borrowed member.** A
    `_nullable` input (const or not) names its pointee value -- and, if
    const, its permission -- as implicits of the callee's signature, which a
    call passing `NULL` has nothing to solve against. Under a null pointer
    the guard is `emp`, so a call now introduces it outright:
    `intro_unless_null_null null (T_pts_to null 1.0R <zero>)` before and
    `elim_unless_null_null null _` after, which pins both implicits by
    structural match and asserts nothing about memory. Only pointees that
    state nothing beyond a `pts_to` qualify -- scalars and structs of them;
    a refinement or an owned pointer field would be a second guarded
    conjunct, and an array has no canonical length -- so those are still
    written by hand (`test/nullable`, `test/struct_pointee_refine`). A
    refinement anywhere in the pointee counts: a struct-level `_refine`, a
    refined field, or either in a nested struct -- exactly the refinements
    the contract states, so a `_plain` nested struct, whose `_refine` it does
    not state, does not count (`refined_pointee` asks `struct_refines` and
    `field_refines`, the walk the contract is built from). Such a pointee is
    also left out of entry 48's take-back, since its supplied guard has two
    conjuncts. The last cases of `test/nullable_const_in` decline and supply
    a struct whose nested member carries a struct-level `_refine`, with the
    guards written by hand, and supply one whose nested member is `_plain`,
    which PAL handles. The
    take-back of entry 48 also covers `&s->f` (and `&u->m`), a field
    opened for the call -- by `field_args` for an input or a union member,
    and by `out_arg` for a single struct field handed to an `_out` -- or
    a field of a local still being filled: the field's resource is taken
    back out of the guard before the field is closed. An input field of
    an object held in contract-stated pieces, and an array field, are left
    alone.
    `test/nullable_const_in` declines, forwards, and supplies a member of
    a borrowed struct; `test/nullable_field_args` supplies struct fields
    and union members, singly and two of one struct, as inputs and
    outputs.

50. **A postcondition that determines the result.** `_ensures(return == E)`,
    with `E` free of `return`, is emitted as `rewrites_to ret E` rather than
    `pure (ret == E)`. It is the same fact, but `rewrites_to` is the form
    Pulse's prover reads as a substitution, which is what a conditional needs:
    a call in a branch binds its result to a branch-local name, and with an
    ordinary equality that name would survive into the branch's
    postcondition under an `exists*` the join cannot get past. `rewrites_to`
    is F\* equality, so only a result whose `==` is F\* equality qualifies --
    machine integers, `_Bool`, and struct values, which C cannot compare and
    a contract compares as records. Floats (IEEE `==`), pointers (possibly
    behind a nullness guard) and an `E` whose translation carries a side
    condition keep the ordinary clause. A struct initialiser is now also a
    contract term -- the record, with unnamed fields zeroed, as in a body --
    so a `_pure` function can build a struct. `test/rvalue_member_branch`
    projects a call result twice, once inside a null-guarded branch;
    `test/rewrites_to_post` covers arithmetic, `_Bool`, `_old(*p)` and a read
    through a non-const pointer, each once over a body that meets it and once
    over one that must be rejected for its `rewrites_to`.

    When `E` names one of the postcondition's own witnesses -- `return ==
    (c->pos < c->len)` on a cursor the call updates -- the result is a term
    over values the caller only knows existentially. Storing it as it is
    makes the local's points-to mention them, and in one arm of an `if` the
    join then abstracts the witnesses apart from the ownership they also
    index. Such a result is stored as a copy, `value_copy`, equal to it by an
    ordinary `pure`. `test/bool_condition_call` stores one in a branch and in
    a loop condition.

51. **A determined call in an assertion.** `_ensures(return ==
    (_Bool)_inline_pulse(f $(A) $(B)))` is a `rewrites_to` too: the
    antiquotations are checked for `return`, and the verbatim text for the
    name the result is bound to (`ret_f`), which inline Pulse can write out;
    a clause that names it keeps the ordinary equality. That is the only
    way to say "this function decides that predicate", and it lets an
    `_assert` name such a call. The rule that nothing is lifted out of an
    assertion still holds, but Pulse reads a call whose postcondition is a
    `rewrites_to` as the term it names,
    without running it, so the call is left in the assertion as a read is.
    Pulse does not check the callee's precondition when it does this, so the
    exception is limited to callees whose whole emitted precondition is
    trivial: no `_requires`, only by-value scalar or struct parameters (no
    pointer, `_nullable`, `_out`, `_consumes` or refinement), no implicit
    binders, and nothing but `requires emp` in the signature. Any other call
    in an assertion is still refused. Divergence is not a precondition: the
    assertion is about the term `E`, which is what the call would return if
    it returned. `test/ensures_determines_result` asserts a determined call;
    `test/ensures_determines_result_requires` is the refusal, for a callee
    with a `_requires`, for one with a pointer parameter and for one whose
    inline Pulse names its result; `test/ensures_determines_result_bad`
    asserts false things of determined calls to callees with real bodies.

    initialized input (whose value the guard would have to name) are left
    to the author as before. `test/nullable_caller_transfer` supplies,
    declines and forwards optional outputs, including a local's address,
    supplies an initialized input and refined structs (one led by a nested
    struct), and declines an output beside a hand-managed array input.

52. **A caller's pointer slot through an untyped out-parameter.**
    `f((void const **)&typed_local)` is how every acquire-a-buffer
    interface is spelled. The old model needed a cell view to carry a
    `ref (ref T)` across to a `ref core_ref`; under Palow both slots are a
    `ptr`, so the only thing in the way was the cast, which hid the
    local's address from the `_out` argument and was refused as "not
    unwritten storage". A cast is now looked through when the storage it
    claims has the slot's own Palow type, and nowhere else. What the
    acquired buffer means is still the callee's `_ensures`: a local whose
    address a callee with hand-written ownership was handed is
    dereferenced on the same terms as one a ghost statement names, leaving
    F* to find the points-to the callee's words grant.
    `test/core_ref_out_cell` acquires, reads and releases such a buffer;
    `test/core_ref_out_cell_bad` is the refusal of a cast claiming another
    Palow type (`(uint32_t *)&int32_local`, `(char **)&int_local`) and of
    a local array's address.

53. **`size_t` is an unsigned integer type.** `+`, `-` and `*` on `size_t`
    emitted `SizeT.add`/`sub`/`mul`, which are checked, so C's wrapping was a
    proof obligation; and `~`, `&`, `|`, `^`, `<<` and `>>` were refused
    outright, `FStar.SizeT` having no such operations. musl's word-at-a-time
    string routines are built on `HASZERO(x) = ((x) - ONES) & ~(x) & HIGHS`
    over `size_t`, which wraps by design. `size_t` now goes through
    `Pulse.Lib.C.SizeT`, the analogue of `Pulse.Lib.C.UInt64` at the
    target's abstract width `8 * Target.ptr_bytes`: the arithmetic wraps
    modulo `Target.addr_limit` with a postcondition that is exact when the
    result fits, so code that never wraps reasons as before; `~x` is stated
    as `addr_limit - 1 - x`; `&` and `|` carry their bounds against the
    operands as well as their `FStar.UInt` meaning; and the shifts owe a
    count below the width, as for the fixed-width types. Since the width is
    abstract, a concrete bitwise result such as `12 & 6 == 4` is not
    computed; what follows from the bounds is. `test/sizet_wrap_bitwise`
    covers `HASZERO`, wrapping and exact arithmetic, the bitwise bounds and
    the shifts.

    The wrapping applies in contracts too: `_requires(i + n <= len)` over
    `size_t` operands is `add_wrap i n <= len`, which a wrapped sum satisfies,
    so it no longer rules out overflow the way the checked `SizeT.add` did.
    A contract that means the mathematical bound must say so, e.g.
    `_requires(n <= len && i <= len - n)`. (An operand that is an integer
    literal still makes the contract arithmetic mathematical.)

    A shift count wider than 32 bits -- a `size_t` or a 64-bit integer --
    is narrowed to the `UInt32.t` that F*'s shifts take by the checked
    `UInt32.uint_to_t (M.v s)`, and the definedness obligation is stated of
    `M.v s` itself. Elaboration casts every count to `uint32_t`, and that
    cast truncates: a count of 2^32 used to become 0, so the shift looked
    defined and `a >> s` verified as `a` (this held for `uint64_t` before
    `size_t` had shifts). `test/sizet_shift_count_bad` and
    `test/u64_shift_count_bad` are the regressions. `mul_wrap` and
    `shift_left` now both state their result as `% Target.addr_limit` of the
    product, so `y <<= 1` is provably `y * two` when `two == 2`.

54. **Walking a pointer through an array.** musl's string functions move
    the pointer instead of indexing: `for (a=s; *s; s++); return s-a;`.
    The ownership of an `_array` parameter stays at its base `var_s`, so
    `*s` after `s++` used to be refused, or focused as if the current `s`
    were still the base. The body is now scanned (`walk_map`) for every
    pointer slot -- a reassigned parameter or a local -- whose values all
    come from one `_array` parameter through copies, `±` an integer,
    `++`/`--` and `?:`. A dereference or subscript of such a slot, or of
    `p++`, `--p`, `p + i` on one, is focused out of the owning array at
    the pointer's current value (`array_focus_at` and its unfocus
    counterparts in `Pulse.Lib.C.Palow.Array`), which asks for
    `walk_ok esize var_s q` -- same provenance, at or above the base, a
    whole number of elements on -- and for the element index
    `walk_idx esize var_s q` to be in bounds. Every loop invariant states
    `walk_ok` for every walked pointer it binds; that much is true by
    construction and survives `+!`/`-!` of a step. The bounds are the
    source's `_invariant`, because one past the end is a pointer C lets a
    loop stop at. A walked pointer the loop does not move is read once
    before the loop instead of rebound, and a `const` array's sequence is
    the entry value throughout (it is held at a fraction nothing can write
    with). In a contract `p - q` between two pointers into the same array
    is `walk_idx p - walk_idx q`, `<`/`<=` compare those positions, and
    `p[k]`, `*p` and `p._length` of a walked `p` are relative to where it
    points. `_old(p)[k]` reads the entry array. `array_walk_base` (emitted
    for arrays a pointer walks) and `walk_is_add` give the facts a
    contract needs to tell a returned walked pointer from `NULL` and to
    match it against `src + i`. `*(unsigned char *)p` on a `char` array is
    the element read and converted (C11 6.5p7), which is what `strcmp`
    returns. A slot whose values come from two arrays, or from an array and
    something else, is refused at the access instead of focused at a
    guess. `s - a` in the body is `ptr_diff`, whose precondition (the byte
    distance fits `ptrdiff_t`) is the caller's: wcslen asks for a length
    bound. A contract comparing or subtracting the array parameter itself
    and a pointer (`s <= p`, `p - s`) reads the array as the plain pointer
    it is (elaboration casts across the pointer kinds). A step back,
    `q -! n`, has its address and provenance from `walk_sub`, triggered on
    the step itself. A subscript is converted to `size_t`, so `p[-1]` is an
    out-of-bounds index that does not verify; `*(p - 1)` is the way to
    read behind a walked pointer. `test/array_pointer_walk` verifies musl's
    `wcslen`, `strcmp`, `memchr` and `memcpy` loops with functional
    specifications, a backward walk and offsets either side of a moved
    pointer; `test/array_pointer_walk_bad` is the refusals.

55. **Positions next to integers.** A position (`p - q` between walked
    pointers) is an `int`, but the elaborator types it `ptrdiff_t` and
    converts the `size_t` it meets to `ptrdiff_t`, so `l - _old(l) ==
    _old(n) - n` came out as an `Int64` conversion of a `SizeT` beside an
    `int`, and `(l - _old(l)) + n` as signed machine arithmetic refused
    for want of an overflow obligation. In a contract and in an `_assert`
    alike, a comparison or `+`/`-`/`*` with a position anywhere inside it
    is now mathematical, and an integer converted to `ptrdiff_t` beside one
    is read as the number it is (`has_ptr_diff`, `ptrdiff_conv`). An
    `_assert` reads a position as `walk_idx` of the pointer's current
    value, as a contract does, rather than as `ptr_diff` divided by the
    element size. A `_exists(size_t i, ...)` whose witness is a position --
    the index where `wcscmp`'s loop stopped -- needs a `SizeT.t` term for
    the solver to try, which an `int` position is not: `walk_size` is the
    position as a `SizeT.t` where it is one, and `walk_size_v` puts it next
    to every `walk_idx` the proof mentions. `test/array_pointer_walk` adds
    musl's `wmemcmp`, `wcsncmp` and `wcscmp` and a `size_t`-bounded
    `wcslen` invariant.

    Only a conversion that keeps every distance's value is looked through
    this way: to `ptrdiff_t`, a signed type of 64 bits or more, or
    `_specint`. Looking through every cast read `(uint8_t)(p - a)` as the
    untruncated count, so an invariant `(uint8_t)(p - a) == i` verified at
    `i == 256`, where C says 0. A distance under a narrowing or unsigned
    conversion is now refused in a contract (`array_pointer_walk_bad`), and
    `(int64_t)(p - a)` is read through (`count_wide`). Positions exist only
    where there are walked pointers -- loop invariants and `_assert` -- so a
    function's `_requires`/`_ensures` cannot subtract pointers.

56. **Words through byte arrays.** musl's fast string functions cast a
    walked `const unsigned char *` to a pointer to `size_t` and read (or
    write) eight elements at once. A walked pointer now stays walked through
    a cast to a pointer to `uint16_t`/`uint32_t`/`uint64_t`/`size_t` and
    back (`walk_root`), with its position still in bytes, and `*w` on such a
    pointer into an array of one-byte elements is a *word access*
    (`word_walk`, `focus_word`): `array_word_focus_T` in
    `Pulse.Lib.C.Palow.Word` splits the array around the `W` elements at the
    position, turns their bytes into the word's `mem_pts_to`, and states the
    value as `word_bytes ev xs pos W v` -- byte `j` of `v`, `word_byte W v j
    == v / pow2 (8*j) % 256` on the little-endian target, is element
    `pos + j`; `array_word_unfocus_T` puts back either the same bytes or the
    bytes of a written word (`word_upd`). All of this is proved from the byte
    representation (`bytelike`: a one-byte element is its own byte), and it
    needs `pos + W <= length` and the word type's alignment. `(uintptr_t)p`
    in a contract is `uintptr_u64 p`, so alignment can be stated and carried
    by invariants. The predicates with quantifiers or `pow2` in them
    (`word_bytes_upto`, `bytelike`, `word_byte`) are opaque to SMT and
    exposed through pattern lemmas: unfolded at a literal byte index, as an
    `if` chain over the literal powers at a symbolic one. Left transparent,
    Z3 spent its time instantiating them and branch-and-bounding over `pow2`.

    The aligned over-read of `strlen` -- a word whose first byte is in the
    array and whose rest may not be -- is undefined in ISO C and cannot be
    proved: there is no `mem_pts_to` for bytes past the array. It is
    *assumed*, in `Pulse.Lib.C.Palow.Overread.fsti` (an interface with no
    implementation), and only for a word read through a pointer declared
    `_pal_overread` (`TypeT::Overread`, a wrapper transparent everywhere
    else; `overreads` checks the declared type of the variable the read
    steps from), where the read is a call to `array_overread_T`: it needs
    `pos < length` and alignment and gives `word_bytes_upto` -- the bytes
    inside the array, nothing about the rest. The marker is on the pointer
    rather than the function so that the trust covers the one read the
    hardware argument is about: every other read in the function, word or
    not, still needs `pos + W <= length` (`test/array_word_overread_bad`
    marks a sibling pointer and reads through an unmarked one).

    Pulse's join of an unannotated `if` loses every fact about a value an
    arm computed, so a word loop inside `if (n && *s != c)` left nothing
    for the byte loop after it -- not even `walk_ok`. A pure `_ensures` on an
    `if`, previously only a check, is now its join (`join_written`): the
    slots the arms write are bound existentially with `walk_ok` for walked
    ones, every other slot is pinned with `with v. assert (...)` to the
    value it has at the `if`, and the clause is stated over them.
    `test/array_word_access` has a `memchr`-like search (alignment prologue,
    word loop in an `if`, byte loop), a word copy, `uint32_t` stores and a
    `strlen` whose word pointer is `_pal_overread`.

57. **Walk follow-ups from musl.** A contract's `s + i` with a computed
    `size_t i` and elements wider than a byte is `elem_ptr esize s i`
    (`Pulse.Lib.C.Palow.Array`), a total ghost pointer: `s +! (esize * i)`
    when that neither overflows `size_t` nor wraps the address space, else
    `s` itself. Its pattern lemmas make it a walk (`elem_ptr_walk`: `walk_ok`
    always, address and `walk_idx == i` in range) and make every walked
    pointer one (`walk_is_elem`), which is the witness for
    `_exists(size_t i, return == s + i ...)`. `walk_map` follows a call whose
    callee's `_ensures` names exactly one pointer parameter as
    `return == p [+ e]` (`returned_arg`), so `z = wmemchr(s, ...)` is a
    walked pointer of `s`; `*z` focuses `s` at `z` and has to prove it from
    the callee's postcondition, which nothing here trusts.

    A loop invariant now keeps `Seq.length inv_val_d == Seq.length val_d`
    for every owned array, when the loop makes no call (a callee's contract
    might not preserve the length), and `_old(d._length)` /
    `_old(d)._length` in an invariant are the entry length (`olds`) rather
    than this iteration's. A cast of position arithmetic to `_specint`, as
    the elaborator puts on `d - ret + n + 1`, is read mathematically like
    the position itself.

    musl's `strncmp` walks `const unsigned char *l = (void *)_l` through a
    `char` array. A read through a walked pointer whose pointee is the
    element type at the other signedness reads the element and converts it
    (`walk_sign_view`, `Body.sign_view`); a write is still refused. The
    elaborator lets a contract subtract or compare pointers to integer
    types of one width and different signedness (`l - _l`), reading one side
    at the other's type. Contract casts accept integer type specifiers in
    any order (`long unsigned int`, `char unsigned`; `int_specifiers` in
    `hauntedc.rs`). `test/array_walk_followups` has `wmemchr`, `wcsnlen`, a
    read through a returned pointer, `s + wcslen(s)`, `wmemset`, `wmemcpy`
    and `strncmp`; `test/array_walk_followups_bad` the refused write and a
    callee that may return either of two arrays.

    musl's `while (n--)` and `if (!n--)` decrement a zero `size_t`, which
    PAL's checked arithmetic refuses; the tests test before decrementing.
    A contract's `size_t` `-` wraps (item 53), so an invariant
    `l - _old(l) == _old(n) - n` says only that the position is
    `_old(n) - n` modulo `2^64` and bounds nothing without `n <= _old(n)`
    beside it; `l - _old(l) + n == _old(n)` implies that on its own.

58. **musl gaps: loop conditions, lent suffixes, spec asserts, aliases.**
    A loop's condition is part of every iteration, so `frame` sees
    `body; cond` when it collects what the loop writes: musl's
    `while ((*d++ = *s++))` moves `d` and `s` in the condition alone, and
    pinning them as unwritten made the invariant unprovable. The invariant
    is still asserted where Pulse's `while` checks it, before each test of
    the condition. `array_focus_at` now also returns its bound as a pure
    fact, which the condition's read needs after the focus is closed.

    An argument for an `_array` parameter that is a walked pointer, or
    `base + i` of an unwalked array parameter (`lent_owner`), lends the
    callee the suffix of the owner's array: `array_lend_at` splits
    `array_pts_to a xs` at the walked pointer `q` into the prefix at `a`
    and `Seq.slice xs (walk_idx a q) len` at `q`, which is what the
    callee's `requires` asks for; `array_return_at` joins the prefix and
    whatever the callee returned as `Seq.append`. The callee's
    `forall (k: SizeT.t)` facts are about the suffix; `index_append_sizet`
    rewrites `Seq.index (Seq.append xs ys) i` (`i >= length xs`) to an
    index of `ys` at a `SizeT` term, so they instantiate at the caller's
    `a[pos + k]`. Only one argument per array is lent in a call, and its
    pointee must be the array's element type (`test/array_walk_lend_bad`).

    `_assert` first tries the body-style translation; when that refuses
    (memory read under a quantifier, `c._length`), `spec_assertion`
    translates it like a one-off loop invariant through `frame` with an
    empty body: the arrays it mentions are bound to their current values
    with `with ... . assert (...)`, walked pointers by their current
    value, and the assertion is a `pure` fact against those
    (`test/assert_quantified_array`, from musl's `wcscspn`).

    `__attribute__((__alias__("old")))` on a function of `old`'s type
    declared in the same file (`aliasTarget` in `cpp/impl.cpp`) is no
    longer refused. The alias is declared with the signature and contract
    of `old`'s contract-carrying declaration; when only the alias has a
    contract, `old` is also declared with it, marked `adopts_signature` so
    that `merge` gives `old`'s definition that declaration's parameter
    types (the `_array` annotations its contract relies on) rather than
    reporting a type mismatch. Two differing contracts meet in `merge` as
    differing redeclarations of the alias.

    `size_t` `/` and `%` in a contract that cannot lean on the `_requires`
    now state their non-zero divisor as a guard (`definedness`), as signed
    arithmetic does, instead of refusing the function; so does
    `(uintptr_t)w % sizeof(size_t)`, whose step lemma `uintptr_rem_step`
    (`Pulse.Lib.C.Palow.Word`) is stated over the `SizeT.rem` it becomes.

    Proof cost: the walk facts are arithmetic on addresses, and musl-sized
    specifications push some queries past the default `--z3rlimit 40`:
    `wcscpy` with its "rest of `d` unchanged" clause needs about 80 and
    `wcsncpy` with it about 120. The tests leave that clause out.

59. **A walked pointer's step, stated once.** Every loop that moves a
    walked pointer has to re-establish `walk_ok` for it, and for `p++` that
    was left to `walk_step`, whose premise -- the new address does not wrap
    -- the solver had to derive from `walk_ok`'s definition, the array's
    `addr_of a + esize * len < addr_limit` and the bound on the position:
    a division by the element size and a product of it with the position.
    That is cheap alone and timed out in a heavy loop body (musl's
    `wcsncat`) even with the bound asserted next to it. The emitter now
    states the step where it happens: before `p++`/`++p` and before
    `p + e` on a walked pointer, `array_walk_next` (`Pulse.Lib.C.Palow.Array`)
    takes the array's ownership and gives `walk_ok` and the new `walk_idx`
    for the stepped pointer, proved once in the library (`walk_next`). Its
    conclusion is conditional on the step staying within the array -- where
    C defines it -- so the call adds no obligation; what is left for the
    solver is that linear bound, which the source's `_invariant` states. A
    step in the array's elements is the pointer's step scaled to them (a
    `uint64_t *` walking a byte array steps 8); a computed step `p + k` is
    stated when the pointer's elements are the array's. The call is skipped
    while the array is split for an access or a call (`pending_close`), and
    `p--` is left as it was (`-!` has its own precondition)
    (`test/array_walk_step`).

60. **Contract casts wrap; early exits keep their condition; `void` byte
    arrays.**
    - *Contract casts.* A cast from `_specint` to a C integer type in a
      contract was read as the number itself, so `(size_t)-1` was `-1` and
      `_assert((size_t)-1 < 1)` verified. Such a cast now reduces the number
      into the target's range, as C's conversion does: a literal is folded
      (`int_literal` also wraps a literal of the target type, so
      `(uint8_t)300` is `44uy`), anything else is
      `spec_to_unsigned 2^w n`/`spec_to_signed 2^w n`
      (`Pulse.Lib.C.Palow.Scalar`), which unfold to `n` when it is already in
      range. A subscript is the exception: the elaborator's conversion of a
      `_specint` index to `size_t` is a position, and one outside the
      sequence fails `Seq.index`'s typing rather than wrapping
      (`index_num`). The conversion from a pointer difference to `ptrdiff_t`
      stays mathematical, as before (`test/spec_cast_wrap`).
    - *Early exits.* Pulse joins the two branches of an `if` and forgets its
      condition, so after `if (c) { return x; }` in a loop body the rest of
      the body did not know `!c`. When exactly one branch of an `if` always
      leaves (return/break/continue/goto), the rest of the enclosing block
      is moved into the other branch (`fold_exits`), in loop bodies and in
      the blocks of an `if` inside one; the function's top level already did
      this for `return`. It is not done when the receiving branch declares
      names the rest could see, when the `if` has an `_ensures`, or when the
      rest has labels (`test/if_exit_rest`).
    - *Equality.* `==` on machine integers is `Int32.eq`/`SizeT.eq`/...,
      like the other comparisons, rather than `=`.
    - *`void` arrays.* `_array void *p` is an array of `unsigned char`
      (`array_elem`); a contract's `((unsigned char *)p)[k]` -- a cast of an
      array to a pointer to its own element type, under a subscript -- is
      `p[k]`, and a `void *` compared with an array is compared as a
      pointer (`test/array_void_bytes`).
61. **A copy of an array's base is the base.** In musl's `wcsncat`,
    `wchar_t *a = d;` is taken before `d` moves, and the body's `a[k]` was
    `Seq.index xs (walk_idx 4 var_d tmp + v k)` -- `tmp` the value read from
    `a`'s slot -- while the `_ensures`' `d[k]` is `Seq.index xs (v k)`. Even
    once `walk_idx_self` made the offset `0`, `0 + v k` and `v k` are
    different terms, so a quantified `_assert` equal to the postcondition
    never E-matched it. Now:
    - *Base copies* (`base_copies`): a top-level `T *a = d;` (or a
      declaration followed directly by that assignment), with `d` an
      `_array` parameter not yet moved, declared or addressed, and `a`
      declared once, never reassigned and not addressed, is the base for the
      whole body. Functions with labels or `goto` have none. The frames of
      loop invariants and quantified asserts state its slot as
      `ptr_pts_to loc_a 1.0R var_d` rather than binding a `tmp_loop_ptr`, so
      `a` is `var_d` there; Pulse checks that equation at every frame, so a
      wrong analysis fails to verify rather than being unsound.
    - *Positions* (`walk_pos`, `pos_op`): a pointer that is syntactically
      the base has position `0`, and `0 + n`, `p + 0` and `p - 0` are not
      written, in contracts and in bodies (`ptr_pos`, `ptr_diff`,
      `pointee_at_in`, `length_of`, `pos_diff`, `body_ptr_pos`). So `a[k]`
      is `Seq.index xs (v k)`, `d - a` is `walk_idx 4 var_d inv_d`, and
      `a._length` is `Seq.length xs`.
      Its definedness guard is the contract's `v k < Seq.length xs`, without
      the `0 <=` a walked position needs.
    - *`_old` in `_assert`.* A quantified `_assert` that the body cannot
      translate falls back to the frame reading, but one with an `_old` was
      refused outright; now only an `_old` naming a parameter a local
      shadows is, so `_old(d[k])` (the entry element) works as in an
      `_invariant` (`test/array_walk_base`).
62. **Integer constant expressions are literals.** musl's
    `#define ONES ((size_t)-1/UCHAR_MAX)` and `HIGHS (ONES * (UCHAR_MAX/2+1))`
    were emitted operator by operator, and each `Int32` operation's overflow
    and division typing obligations timed out in strchrnul's heavy word
    loop. `trRValue` now first asks clang (`isIntegerConstantExpr`,
    `EvaluateAsInt` with no side effects, no UB and no notes) for the value
    of an integer, non-`bool`, non-enum expression with at least one operator
    and emits it as one literal of the expression's type
    (`0x0101010101010101sz`, `128l`). Leaves that are names (enumerators),
    `sizeof`/`_Alignof`/`offsetof` are not folded: PAL keeps `sizeof`
    symbolic at `size_t`, which allocation patterns rely on. An expression
    with undefined behaviour stays unfolded, so its obligation still fails
    (`test/int_const_fold`).
63. **Contracts promote.** Contract expressions are parsed by PAL, not
    clang, and were typed at the meet of their operands' types: musl
    memcmp's `return == ((const unsigned char *)vl)[i] -
    ((const unsigned char *)vr)[i]` became a byte `sub_wrap` converted to
    `int`, while the code computes the `int` difference. `elab` now applies
    the integer promotions to `-`/`~` operands and to arithmetic and
    comparison operands narrower than `int` (an equality or order between
    two operands of one narrow type is unaffected and left alone). The
    item-60 cast semantics (`spec_to_unsigned`) are unchanged
    (`test/spec_int_promotion`).
64. **A local copying an `_array void *` is the array.** In
    `const unsigned char *s = m;` with `m` an `_array const void *`, the
    initialiser is a cast of an array pointer of `uint8_t` to `uint8_t *`;
    `refine_decl_pointer_kind` now gives the local (and the cast) the array
    kind, as for a typed copy, so `s[n]` and `s + n` work (musl's
    `memrchr`).
65. **Focus at the walked pointer itself.** `*p` on a walked pointer was
    focused by `array_focus_at ... q 0sz`, whose element is
    `Seq.index xs (walk_idx e a q + 0)`; `array_focus_here`,
    `array_unfocus_here` and `array_unfocus_read_here` state the `i == 0`
    case with `walk_idx e a q`, the term a contract writes.
65. **`char` arrays as bytes.** An `_array void *` parameter is an array of
    `uint8_t`, so passing a `char` array (`int8_t`) to it failed with
    `seq Int8.t <: seq UInt8.t` (musl's `strrchr` calling `__memrchr`).
    `array_retype` (`Pulse.Lib.C.Palow.Array`) turns an
    `array_pts_to t_repr ... xs` into an `array_pts_to u_repr ...
    (seq_map f xs)` whenever every `t_repr x b` is `u_repr (f x) b`;
    `array_int8_as_uint8` and `array_uint8_as_int8`
    (`Pulse.Lib.C.Palow.Word`) are its instances for `int8_to_uint8` and
    its inverse, which keep the byte. `call` brackets the call with the two
    (the second after the callee's post-state is rejoined), and the
    callee's sequence is `seq_map int8_to_uint8` of the caller's, so its
    `((unsigned char *)p)[k]` is the caller's `(unsigned char)s[k]` and a
    byte it writes comes back as the `char` with that representation. A
    pointer the callee returns into the array is a walked pointer of the
    `char` array (`strnlen` calling `memchr`). Wider element types are
    refused for now (`test/array_char_as_bytes`,
    `test/array_wide_as_bytes`).
66. **`_specint` subscripts carry their guard.** Item 60 dropped the offset
    from `a[k]` on the array's base, and with it the `0 <= walk_idx + k`
    guard, leaving `Seq.index xs k` with `k: int`, which needs a `nat`; an
    invariant `_forall(_specint k, d - a <= k && k < a._length ==> ...)`
    no longer typechecked. A subscript that may be negative (`_specint`,
    `ptrdiff_t`, a signed type) is guarded by `0 <= k /\ k < Seq.length xs`
    again (`test/spec_index_guard`).
67. **Unsigned contract arithmetic is a number.** In musl's `wcsncat` the
    postcondition `_exists(size_t m, ... _forall(size_t k, ... d[m + k]
    ...))` timed out. `m + k` was the machine integer `m `add_wrap` k`
    (`SizeT.add` where `size_t` does not wrap). Z3 picks `SizeT.v k`-style
    triggers for the unannotated quantifiers, and every instance made
    another `size_t` term, `add_wrap m k`, whose typing and equation axioms
    gave another `SizeT.v` to trigger on: tens of thousands of instances
    per hypothesis. `Spec::num` now reads unsigned `+`, `-`, `*` as the
    mathematical result reduced modulo the type's range,
    `spec_to_unsigned m (v a + v b)`, the form item 59 gives casts. A
    partial operator adds its definedness guard instead and is the plain
    sum. Either way the term is an integer and creates nothing to trigger
    on, and the value is unchanged (`test/spec_unsigned_index`).
    That alone does not make `wcsncat` verify. Its final `_assert`, the
    `_ensures` verbatim, seemed to verify while the identical postcondition
    failed, but Pulse discharges `assert (pure p)` obligations after the
    statements that follow, so the failing return hid it: with the return
    admitted the `_assert` times out the same way. The goal is an
    `exists`/`forall` alternation proved from seven others of that shape,
    each a refinement hypothesis whose `iff` encoding Z3 keeps instantiating
    on every `size_t` term in scope.
68. **Joins PAL supplies for an `if`.** Pulse's own join after an `if`
    whose arm moves a walked pointer (musl `memchr`: a word loop inside
    the arm) abstracts the pointer's value and keeps no fact about it, so
    the next loop's invariant failed on the arm that did not move it. An
    `if` without `_ensures` that writes locals and is directly followed by a
    loop with pure invariants now takes those invariants as its `_ensures`
    (the pure join), which is exactly what the loop needs on
    entry (`loop_entry_joins`, `test/if_loop_join`). And when an arm has a
    loop and the `if` is followed only by straight-line code ending in
    `return` (musl `wmemmove`, a copy loop in each arm), Pulse could not
    eliminate the `match cond with true -> exists* ... | false -> exists*
    ...` it built for the join; that tail is now copied into both arms, as
    `rest` already did for arms that return (`copyable_tail`,
    `test/if_loops_tail`).
69. **Bitwise operators in contracts.** `&`, `|`, `^`, `~`, `<<`, `>>` on
    unsigned operands are `FStar.UInt.logand #w` etc. over the operands'
    numbers (`~x` is `2^w - 1 - x`, as in the body), `w` the operand's
    width (pointer width for `size_t`), so body
    facts about machine words relate to them by the machine operations'
    specifications. A shift's amount is guarded `0 <= s /\ s < w`; an
    integer cast on the amount is dropped under that guard. A `_specint`
    on the left of a shift has no width and is rejected
    (`test/spec_bitwise`).
70. **Sign-changing views of local aliases.** A local initialised from an
    `_array` at the other signedness of its byte element
    (`const char *src = _src;` on an `_array void *`, musl's `swab`;
    `const unsigned char *l = (const void *)l0;` on a `char` array,
    musl's `strverscmp`) was refused with "cannot subscript". The
    elaborator now sees through pointer casts when it records a local as
    another name for an array (`strip_ptr_casts`), and an element access
    through such a local (`place_sign_view`) focuses the array at its own
    element type and converts: a read is `int8_to_uint8`/`uint8_to_int8` of
    the element, a write stores the converted value, which is the same
    byte (`int8_to_uint8_value`, `uint8_to_int8_value` in
    `Pulse.Lib.C.Palow.Word`). The same conversion makes a write through a
    walked pointer at the other signedness work, which item 56's
    `test/array_walk_followups_bad` refused; that case moved to
    `test/sign_view_alias`.
71. **Contract casts between machine integers.** `(size_t)n` of an
    `ssize_t` in a contract was the machine conversion
    `sizet_of_int64 n`, whose typing needs `n` to be a valid `size_t`
    already, so `n <= 0 || (size_t)n <= len` did not typecheck. A cast
    between C integer types is now the source's number when the target
    holds all its values, and `spec_to_unsigned`/`spec_to_signed` of it
    (item 59) otherwise.
72. **The offset bound as a fact.** `array_offset_fits_at` also ensures
    the bound it requires, `walk_ok a q /\ walk_idx a q + i < length`.
    The `array_focus_at` that follows needs exactly that as a refinement,
    and in a loop with quantified invariants (musl's `swab`) re-deriving it
    for the second call timed out where finding it as a hypothesis does
    not.
73. **A loop body ending in an exiting `if` releases on the other arm.**
    With item 61 the rest of a loop body after `if (c) return ...;` is the
    `if`'s else arm, but the body's cleanup (releasing its locals) still
    came after the `if`, so Pulse joined the arms first. Its join forgets
    the falling-through arm's pure facts (`c == false`) when that arm has
    a nested `if` of its own (musl's `strverscmp`:
    `if (!c) return 0; if (...) dp = i+1;`), and the invariant then failed.
    When the body's last statement is an `if` without `_ensures` exactly one
    of whose arms exits, the cleanup now goes at the end of the other arm,
    so the `if` is the body's tail and each arm is checked against the
    invariant without a join (`test/sign_view_alias`).
74. **Empty `asm` statements.** `__asm__ __volatile__ ("" : : "r"(d) :
    "memory")` (musl's `explicit_bzero`) executes no instruction; it only
    keeps the compiler from dropping the stores before it. An `asm`
    statement with an empty template, no outputs and no `goto` labels is
    translated as its input expressions, evaluated for their side
    effects; clobbers are irrelevant to the model. Any other `asm` is still
    refused (`test/asm_barrier`, `test/asm_reject`).
75. **A label's `_ensures` is an assertion like `_assert`.** At each
    `goto` (and at the fall-through into the label) the label's
    `_ensures` was translated by the plain statement-assertion path, which
    loads every object it mentions, so `_length`, quantifiers over array
    contents, `_old(p)[k]` and `_old(p[k])` were refused. It now goes
    through the same path as `_assert` (`stmt_assertion`), falling back to
    reading the clause as a contract over the current frame
    (`test/label_array_ensures`, modelled on musl's `strlcpy`).
76. **`_length` in contract arithmetic; dropped clauses say where.**
    `1 <= s._length - k` was dropped as "this expression in a contract"
    (issue #449): `_length` is a `_specint`, and specification arithmetic
    translates its operands with `value`, which only knew `_length` under a
    `(_specint)` cast. `value` now reads `_length` itself, so the
    difference is the mathematical one (`test/spec_length_sub`,
    `test/spec_length_sub_bad`). The diagnostic for a dropped contract was
    reported at the function definition and named only the kind of
    expression. A clause's error now carries the location of the clause, or
    of the offending subexpression where one is known, and the expression's
    text; `weakenings` reads that location back so the error points into the
    prototype (`test/spec_dropped_at`).
77. **Local arrays in contracts.** `bs[0]` for a local array
    `size_t bs[4]` in an `_invariant`, `_assert` or `if`/label `_ensures`
    was "`*bs` in a contract": the frame bound the array's contents
    (`inv_bs`) as a local value, but only global arrays were registered as
    pointees. `frame()` now registers a local array as a pointee bound to
    that sequence, so `bs[i]` is `Seq.index inv_bs i` under the usual index
    guard. An array declared without an initializer is held in the
    `option` view until it is handed off whole, and is entered in `maybes`:
    reading a cell is `Some?.v` and claims `Some?`, as for an `_out` array
    being filled (`test/local_array_spec`, `test/local_array_spec_bad`;
    musl's `strspn`/`strcspn` byte sets).
78. **An annotated `if` at the end of an annotated block.** An `if` with
    `_ensures` that ended an arm of another annotated `if`, or a loop
    body, was in tail position under an expected postcondition, and Pulse
    refused it as "Multiple annotated postconditions" (musl's `strlcpy`,
    where the outer `if` precedes the byte loop). Every annotated `if` is
    now followed by `();`, which takes the tail position and is checked
    against the outer expectation from the inner `if`'s postcondition
    (`test/if_ensures_tail`).
79. **Sign views in invariants.** A subscript of a local viewing a `char`
    array as `unsigned char` (`l[i]` with `const unsigned char *l =
    (const void *)l0`) in an `_invariant` or `_assert` was `Seq.index` of
    the `char` sequence used at `UInt8`, which does not typecheck (musl's
    `strverscmp`). The contract read now converts the cell to the view's
    type, the conversion the body's read makes (`test/sign_view_spec`,
    `test/sign_view_spec_bad`).
80. **Current contents of a walked parameter, from its entry position.**
    No new mechanism: a `_specint` subscript of a walked pointer is
    already read at `pos + k` with `0 <= pos + k` as its well-formedness,
    so `d[k - (d - _old(d))]` is the current element `k` of the array
    `d` was walked through, and musl's `__stpcpy` byte loop states what it
    has copied with it (`test/array_walk_relative`).
81. **Fresh heap arrays as return values.** `_allocated _nullable _array
    T *` on a return was rejected; the contract now returns
    `unless_null ret (exists* val_return n_return. array_pts_to ...
    val_return ** freeable ret n_return ** pure (n_return == esize *
    len val_return))`, with `return[k]` / `return._length` read off
    `val_return` under the guard. In the body a `char`-sized `malloc(n)`
    is an `n`-element array block (as `malloc(n * sizeof(T))` already
    was), and `memcpy(d, s, n)` into such an unfilled block is the byte
    copy `array_copy_maybe` (machine `memcpy` between the `option` view of
    `d` and the source's representation), whose value is `d` itself,
    unbound, so `return memcpy(d, ...)` hands back the block. At the
    return `array_somes` moves the block to the plain view, which needs
    every cell written (musl's `strdup`/`strndup`; `test/alloc_array_return`,
    `test/alloc_array_return_bad`). Callers cannot take over a returned
    array yet; `wmemcpy` into a block (`wcsdup`) is item 83.
82. **`_cursor` out-parameters.** `strsep(char **str, ...)` reads a
    position `*str` into a terminated array, splits a token off it and
    stores back a pointer into the same array, or null. `_cursor T **p`
    makes the pointee `_nullable _array T *`, and the contract owns the
    array under a virtual parameter `p__arr`: `ptr_pts_to var_p 1.0R
    var_p__arr ** unless_null var_p__arr (array_pts_to ... var_p__arr
    1.0R val_p__arr)` on entry, the same at the entry base with fresh
    `var_p__arr'`/`val_p__arr'` on exit. Contract `*p` is `var_p__arr`
    (`var_p__arr'` in an `_ensures`), `(*p)[k]` reads `val_p__arr`,
    `_old(*p)[k]` reads `val_p__arr'`, and `*p - _old(*p)` is
    `walk_idx esize var_p__arr var_p__arr'`. In the body `p__arr` is an
    array parameter whose base is the erased `var_p__arr`: a local read
    from `*p` walks it, and its null test asserts it equals `var_p__arr`
    and opens the guard (`elim_unless_null` plus `array_fits` and
    `array_walk_base`) in the live arm. Storing a walked pointer or null
    back into `*p` is a plain pointer store. Two fixes came with it: a
    `_nullable _array` parameter's contents may be named in a contract,
    each such clause read under `not (is_null var_a)`; and reading a local
    that only aliases an array parameter (`char *s = a; return s;`) emitted
    the unbound `var_s` instead of `var_a`. An `if` whose arm writes an
    element through a walked pointer (`if (*end) *end++ = 0; else end =
    0;`) now has its copyable tail copied into both arms, as an `if` with a
    loop already did: Pulse types the arm's `Seq.upd` at the join, outside
    the facts that bound the position. Callers of `_cursor` functions are
    refused for now (musl's `strsep`; `test/cursor_strsep`,
    `test/cursor_strsep_bad`, `test/cursor_diag`). `strtok_r` is not
    covered: its token pointer comes from either `s` or `*p`, i.e. two
    different arrays, depending on the path.
83. **`wmemcpy` into a fresh heap array.** `wcsdup` copies with
    `wmemcpy(d, s, l + 1)` into `malloc((l + 1) * sizeof(wchar_t))`. Like
    `memcpy` (item 81) it is a reserved name with a fixed meaning, the
    copy of `n` wide chars, so it goes to `array_copy_maybe` with the
    element size and `n * esize` bytes instead of through a contract that
    wants an initialised destination. Source and destination must have
    the same element type (musl's `wcsdup`; `test/alloc_wide_return`,
    `test/alloc_wide_return_bad`).
84. **Existential witnesses.** A callee's existential precondition (musl's
    `strncasecmp` wants some `i < n` where the strings end or differ) is
    proved by Z3 only if it can guess the instance, and a witness that is
    a computed term (`t - (h - _old(h))`, `n - 1`) it rarely guesses in a
    heavy context. `_exists(T i = w, p)` is parser sugar for `_exists(T i,
    i == w && p)`, and the emitter turns any existential with a top-level
    conjunct `i == w` (`w` free of `i`, and the comparison reading `i` as
    its plain number, checked by translating both and comparing) into
    `let i_wit : int = w in range /\ (let i : T = conv i_wit in p)`:
    `0 <= w /\ SizeT.fits w` with `SizeT.uint_to_t` for `size_t`,
    `pow2` bounds with `uint_to_t`/`int_to_t` for fixed-width integers,
    nothing for `_specint` (`0 <= w` for `_nat`). Contract equality
    compares numbers, so this is the same proposition as the `exists`,
    in hypotheses as well as goals; other types keep the `exists`. Both
    the contract translator and the body assertion translator do this
    (`test/exists_witness`, `test/exists_witness_bad`).
85. **Invariant re-establishment per conjunct (`--split-invariants`).**
    musl's long loop invariants (`strlcpy`'s word loop, `strncat`) make
    one large query of the invariant check at the end of the body, which
    times out or is flaky, and a failure does not say which clause broke;
    this F* has no `--split_queries`. With the flag, where the body falls
    through to its closing brace (no `_requires` on the loop, the body not
    always leaving), every conjunct of the invariant -- each `_invariant`
    clause split at top-level `&&`, under the `_Bool` conversion a clause
    carries -- is first emitted as its own body assertion
    (`stmt_assertion`, against the loop head's scope and slots, so a body
    local cannot capture a name), in order, so later conjuncts have the
    earlier ones as hypotheses (`s[i - 1]` after `0 < i`). Ownership
    clauses are skipped; the first conjunct that cannot be written as an
    assertion ends the list. Pulse's own check of the invariant follows.
    Measured on musl: `strlcpy` goes from 27 to 53 assertions and reports
    its one failing clause (`ws - s + n + 1 == _old(n)`) where the whole
    check reported an earlier alignment clause; `strncat` (24 to 33)
    reports the quantified clause that fails. It is not on by default: a
    quantified clause asserted alone can time out where the whole check
    passes (`test/exists_witness`'s `scan`). Two body-assertion gaps it exposed
    are fixed for every `_assert`: `p <= q` on pointers into one array
    compares positions (it was an ill-typed `ptr` comparison), and
    `(char *)wd - d0` for a view `wd` walked over a `char` array is a
    position difference; a pointer difference whose positions are unknown
    is now an error instead of an ill-typed subtraction
    (`test/invariant_clauses`, `test/invariant_clauses_bad`). A body
    assertion's `w + n` steps `n` of `w`'s own elements, as a contract's
    does, and `p - q` between pointers whose element type is not their
    array's (`wd - w0` for words over bytes) is refused in both: a
    position counts the array's elements, so it would have been a byte
    count where C means words (`test/ptr_word_step`,
    `test/ptr_word_step_bad`, `test/ptr_word_diff_diag`).
86. **`add_add` has no SMT pattern.** `(a +! m) +! n == a +! SZ.add m n`
    was keyed on `(a +! m) +! n`, which E-matching finds across every
    pointer equality in a query: a walked pointer and the base it is
    lent at (`array_lend_at`/`array_return_at`), `tmp +! 1sz` chains of
    a loop. On musl's `wcscat` (logged query, Z3 5.3.0) it was
    instantiated 9-18k times, each instance a new equation and a new
    `SZ.fits (v m + v n)` term, on which `FStar.SizeT.fits_lte` (a
    two-pattern `SMTPat` on `fits x; fits y`) fires pairwise: 6.3M
    instances in 70 s, and the goal did not finish in 300 s; without
    the axiom all nine goals were unsat in 1.3 s. Z3's rlimit barely
    counts this work (90 s was about 6 F* rlimit units), so
    `--z3rlimit` did not bound it either. The lemma is now an ordinary
    one: `Pun.mem_carve`/`mem_uncarve`, `Aggregate` and the two pool
    tests' `rewrite each` call it. No generated proof relied on it.
    The other pointer patterns were checked for the same shape: those
    on `addr_of (a +! n)`, `prov_of (a +! n)`, `a +! 0sz`,
    `(a +! n) -? n` and `(a -? n) +! n` produce no new `+!` term, and
    `walk_is_add`/`walk_is_elem` produce one `a +! d` / `elem_ptr`
    term per `walk_ok` fact. The `elem_ptr` one is again a `walk_ok`
    (`elem_ptr_walk`), but it is equal to the pointer it came from as
    soon as its offset fits, which closes the cycle by congruence; the
    profile of `wcscat` named only `add_add` and `fits_lte`. Measured
    with the musl verify flow on a loaded machine (before -> after):
    `wcscat` 3745 s, failing -> 282 s, verified; `strcat` 197 s ->
    195 s; `strlcpy` (2447 s -> 2512 s) and `strncat` (3017 s ->
    2462 s) fail the same way in both (proof gaps in the current
    annotations, unrelated). `strspn` failed after 2852 s before, with
    two goals of its 135th query running out of rlimit; afterwards those
    goals succeed (18 s and 54 s) and checking goes on to the later
    queries, which take long enough that the run did not finish within
    the measurement bound.
87. **Wall-clock bound per Z3 query.** `test/verify.mk` takes an
    optional `Z3_TIMEOUT_MS` (`make Z3_TIMEOUT_MS=300000 ...`) and passes
    it to Z3 as `--z3cliopt timeout=<ms>`. Item 86 showed that Z3's
    rlimit does not bound wall time: a matching loop ran for hours on a
    few F* rlimit units, and a test (Fermat's n = 3 with
    `--z3rlimit 1000000`) used about 11 units in 5 s. With the option, Z3
    cancels such a query, and F* reports an ordinary Error 19 ("The SMT
    query timed out", query stats `unknown because canceled`) and goes on
    with the rest of the module. The bound applies to each check-sat, so
    fuel/ifuel retries multiply it, and a bound so small that Z3 cancels
    its own setup surfaces as Error 276 ("Unexpected output from Z3"),
    which is also a failure. Since wall time depends on load, the option
    is a safety net against runaway queries, not a proof budget; it is
    unset by default, and test results don't depend on it.
88. **A flexible struct as a union member, and wide struct views.** A struct
    ending in a flexible array member was not a union member: it has no
    size, and an arm needs one. In a union, the tail takes the room the
    union leaves it -- `(sizeof(union) - offsetof(tail)) / sizeof(elem)`
    whole elements -- so the arm is given a synthetic struct `S__fill<k>`
    with a `k`-element array in place of the tail. Reads, writes and
    contracts through the arm see a fixed-length array, and a subscript
    past `k` fails its bound (`union_flex_fill`, `union_flex_fill_oob_bad`).
    Separately, `_reveal`/`_conceal` of a struct with many nested struct or
    union fields had the solver unfold every nested `_repr`. Those proofs
    need only congruence, so each is checked under `--using_facts_from`
    that hides the nested `_repr` definitions; a zero-size field's is left
    visible, since its proof is the definition.
89. **`_cursor_from(s)`: a cursor seeded by an array parameter.** musl's
    `strtok_r(char *s, const char *sep, char **p)` tokenises `s` when it
    is not null and resumes from `*p` otherwise; on the first call `*p` is
    uninitialised. `_nullable _array char *s, ..., _cursor_from(s) char
    **p` says so: the cursor starts at `s` if `s` is not null and at the
    incoming `*p` if it is, and only then is `*p` read. The slot's entry
    ownership is `null_or var_s (ptr_pts_to var_p 1.0R var_p__arr)
    (ptr_pts_to_uninit var_p)` (`Pulse.Lib.C.Palow.Nullable.null_or`:
    the first resource when `var_s` is null, the second otherwise), and
    the cursor's array `p__arr` is owned at `var_s` when it is not null,
    at the incoming `*p` otherwise; `s` owns nothing of its own. On exit
    the slot is an ordinary `_cursor`'s. In the contract `_old(*p)` and
    `(*p)` (in a `_requires`) name that effective start, so the clauses are
    `_cursor` clauses: `_old((*p)[k])` the entry contents, `_old(*p)[k]`
    the exit contents, `*p - _old(*p)` where the cursor ended up. The body
    is musl's unchanged: the test `!s && !(s = *p)` is split so that the
    seed test is an `if` of its own (`split_seed_and`), whose arms settle
    the slot (`elim_null_or_null` / `elim_null_or`), the seed becomes the
    array's base where it is not null, and `s = *p` walks it where it is.
    `**p` and `*(*p)++ = 0` are hoisted into a fresh local read out of the
    slot (`hoist_cursor_derefs`), so they are walks of the cursor's array;
    `(*p)++` itself is a walk. Calls of read-only callees on a cursor
    position (`strspn(s, sep)`) lend the array as for an `_array`
    parameter, and a lend to a `const` parameter now hands the array back
    whole at its old value (`array_lend_whole_at` /
    `array_return_whole_at`) instead of as an append of the lent slices,
    which the token clauses could not see through (`lent_index_back`,
    `append_lent_slices` in Palow.Array). Writable lends keep
    `array_lend_at` without `lent_index_back`, whose extra facts slowed
    `wcscat`'s postcondition (`test/array_walk_lend`) past its limit.
    Three contract changes came with it:
    - `return - X`, where `X` is a position in an array (`_old(*p)`), is
      the returned pointer's position in that array (`ret_pos`), so a
      token's start can be named: `_exists(size_t l0 = return -
      _old(*p), ...)`. Z3 does not find a `SizeT` witness that no term
      names, such as `l0 + l`.
    - Guards (the well-formedness conditions of a subscript or a
      division) that `&&`, `||` or `==>` copy up from the right operand
      are marked as implied, and only a `forall`'s premise repeats them;
      conjunctions, `exists` and whole clauses use the unmarked ones.
      Along a chain of `&&` this kept the clause linear, not quadratic,
      in its length. The marking is undone where it would be unsound: under
      `!`, in the left operand of `||` or `==>`, and on both sides of a
      `_Bool` `==` (`<==>`), where a guard the right operand implied is no
      longer implied (`test/contract_guard_negation`,
      `test/contract_guard_iff_bad`), and loop invariants keep only the
      guards they need, never the marker.
    - A test case may carry an `fstar_opts` file whose contents the test
      Makefile appends to the F\* command line (`cursor_strtok` needs
      `--z3rlimit_factor 5`, as musl's `strtok_r` does).
    `test/cursor_strtok` states `strtok_r`'s full behaviour (leading
    separators skipped, token up to a separator or the terminator, the
    separator overwritten, `*p` past it or null, null when only
    separators remain) and verifies in about 7.5 min;
    `test/cursor_strtok_bad` reads `*p` when `s` is not null and fails
    (`ptr_pts_to var_p` is not held).
90. **`_base(d)[k]`: a walked parameter's current contents from its entry
    position.** musl's `__stpcpy` walks `d` itself, so item 80's
    `d[(_specint)k - (d - _old(d))]` was the only way to name the current
    element `k` of the array from where `d` started. `_base(d)[k]` is
    sugar for exactly that, expanded by the parser, for any expression
    that is a walked array parameter `d`; it is the current contents, not
    `_old(d)[k]` (the entry contents). Either spelling is emitted as
    `Seq.index val_d k`, the array's element `k` with `k` as the index
    term, not `walk_idx .. + (k - walk_idx ..)`: the same term as a base
    local's `a[k]` and as the contract's `d[k]`, so the quantifiers over
    `k` trigger alike and the solver has no arithmetic to undo (musl's
    `__stpcpy` loops timed out on the long form). `test/array_walk_base_sugar` is
    stpcpy's byte loop `for (; (*d = *s); s++, d++); return d;` with its
    full contract; `test/array_walk_base_sugar_bad` is off by one.
91. **`p += k` over wide elements by a variable count.** A walk step
    `s += wcsspn(s, sep)` on a `wchar_t *` emitted `array_walk_next ... k
    (4sz `SizeT.mul` k)`, whose conclusion is conditional on
    `SizeT.v n == 4 * k`; in `wcstok`'s larger context Z3 did not recover
    that product for `SizeT.mul`, and the token's position in the array was
    lost. A step by a variable count over elements wider than a byte now
    emits `array_walk_next_mul ... q k`, whose conclusion states, from the
    array's ownership, that `esize * k` fits and the stepped pointer
    `q +! SizeT.mul esize k` is at index `idx + k` (when that is within
    the array), so the product is never left to the solver. Constant and
    byte steps are unchanged. With it musl's `wcstok` (item 89's
    `strtok_r` over `wchar_t`) keeps the token's position, and every
    obligation but one return's postcondition verifies; that one times
    out even at `--z3rlimit_factor 20`, although each of its clauses,
    asserted separately just before it, verifies: the postcondition
    (an `exists` over five clauses, with `wcscspn`'s `exists m`) is too
    large a query, not a missing fact.
92. **Aliases through loaded pointers.** An alias `q = &h->s->seq` was
    re-evaluated at each use, but `stable_names` only kept the *names* in the
    place fixed, not the pointers it loads through them. After a call that
    stored another pointer into `h->s`, `*q = 5` was emitted as a store to the
    new `h->s->seq` while C stores to the old one, so an `_assert` about
    `h->s->seq` verified that the program falsifies. Each pointer an alias's
    place loads (and each index that reads memory) is now bound to a
    `__pal_snap_<n>` local when the alias is set, and every statement that
    uses the alias asserts the load still equals it. `*q = f(h)` is split so
    the check follows the call; other statements that call a function and use
    such an alias, and loop conditions that use one, are refused. An
    `_assert` and the `$(...)` of a `_ghost_stmt` read the place too, so they
    are checked the same way (`alias_loaded_pointer`,
    `alias_loaded_pointer_bad`, `alias_loaded_pointer_call_bad`,
    `alias_loaded_pointer_assert_bad`).

93. **Aliases bound by a getter.** `q = get(o); q->a = 1;` was refused ("a
    dereference of local `q`, whose target the contract does not grant")
    even when `get` says `_ensures(return == &o->in)`, while `q = &o->in`
    went through. `alias_map` now reads such a contract (`returned_place`)
    and makes `q` an alias of `o->in`; the emitter makes the call and asserts
    `result == &o->in`, snapshots of loads in the place are taken after the
    call, and `q = NULL; ... q = get(o)` drops the dead init as for `&`. The
    binding is no longer mistaken for a store through `q` by
    `split_alias_stores`. The call's arguments are read before it, so an
    alias with snapshots among them is checked as at any other use
    (`alias_call_result`, `alias_call_result_bad`,
    `alias_getter_arg_stale_bad`).
94. **Literals stored into a struct that holds an overlay union.**
    `p->in = (struct s){0}` failed in F* ("Identifier not found:
    struct_s_write"): such a struct has no whole-value writer, but the
    emitter called one. The store is now split into a store per field, with
    omitted fields zeroed and an overlay union's part stored to its
    initialized arm (an omitted union's first member), field by field when
    the arm is a struct. C leaves the union's other bytes unspecified, so a
    store to the arm alone, which keeps them, is the C store only when the
    arm covers every byte of the union with no padding; any other such
    literal is refused (`overlay_struct_literal`,
    `overlay_struct_literal_stale_bad`).
95. **`_assert(p != NULL)` on an owned parameter.** It failed even though the
    contract grants `p`'s pointee: Pulse does not derive non-nullness from a
    points-to by itself. Before an assertion, each `p != NULL` conjunct over a
    parameter whose pointee is granted whole now calls the type's
    `_pts_to_not_null` lemma, and an overlay union has one
    (`union_U_pts_to_not_null`) (`assert_param_not_null`).
96. **Contracts through an `_owning` member.** A contract that read through an
    owned pointer of an overlay union's `_owning` member, as in
    `_requires(r->params.ctx->count >= 1)`, was weakened ("whose ownership
    the contract does not state"), because contract paths looked only for a
    struct's ownership. The union's ownership is that member's struct's, so
    such a path now reads it there (`overlay_union_own`).
97. **Overlay unions of one integer type.** Reading one member of such a union
    needed that member's bytes to be readable, which callers had no way to know and had to be
    told through a `_requires` on every function on the way. The union is now
    the integer (see "Unions of one integer type") (`union_same_type`). A
    member with a refinement keeps the union an overlay, since one type
    would lose the refinement or impose it on the other members.
98. **Getters that may return `NULL`.** `q = get(o)` with `get` declared
    `_ensures(return == NULL || return == &o->in)` left `q` a pointer object,
    so `q->a` needed ownership at whatever `q` held, which the caller only had
    as part of `o`. `returned_place_k` now accepts that form too; `q` becomes
    an alias that is also stored (`nullable_aliases`), its value is read from
    its slot, the binding asserts `q == null \/ q == &o->in`, and
    `guard_nullable_aliases` puts `_assert(q != NULL)` before each statement
    that uses `q` other than to test it, an `_assert` or a `_ghost_stmt`
    included (`alias_call_maybe_null`, `alias_call_maybe_null_bad`,
    `alias_call_maybe_null_eq_bad`, `alias_nullable_assert_bad`).
99. **Lending a field reached through an owned pointer.** `f(&p->ctx->a.b)`
    was not lent at all: the address was computed and the call made with
    nothing for the callee's precondition. It is now opened like a read and
    closed after the call (`own_deep_lend`, `own_deep_lend_bad`). The checks
    that a stored alias still names the same place open ownership too; they
    now close it before the statement runs, since a call in the statement
    opens what its arguments need without seeing anything opened outside it,
    and the two would scatter the same ownership twice.
100. **What an owned pointer reaches is not null.** Scattering an object's
    ownership hands out a points-to for each object its owned pointers reach,
    and a points-to rules out null, but nothing said so: a getter returning
    `&o->ctx->in` could not promise `return != NULL`. The scatter is now
    followed by each such target's `_pts_to_not_null`
    (`owned_targets_not_null`), and the struct lemma, which needed a field at
    offset zero with a lemma of its own, may use any single-object field:
    the field and the struct share a provenance, and null has none
    (`null_addr`) (`own_target_not_null`, `own_target_not_null_bad`). The
    snapshot-check case of 99 is covered by `own_deep_lend`'s `read_asserted`.
101. **Owned pointers across a loop or an `if` with `_ensures`.** The frame
    of a loop invariant, or of a conditional's `_ensures`, held a parameter's
    points-to but not the ownership of what its pointers reach, so a body
    that used it was not translated. The frame now carries that ownership too:
    at the entry value for a parameter the body cannot change, and otherwise
    at a fresh value that is bound along with the parameter's, so a clause
    such as `r->c->has` reaches through the pointer and `_old` refers to the
    entry state. As with the points-to, what the clause does not restate is
    forgotten (`own_frame`, `own_frame_bad`).
102. **A flexible-array union arm lent as its struct.** A union arm whose
    type ends in a flexible array, padded out by a wider arm, is modeled at a
    fixed tail length (`S__fill<k>`), while a callee takes the flexible struct
    `S`. Passing `&u->arm` now converts the arm to `S` for the call and back
    afterwards (`S__fill<k>_to_flex`, `_of_flex`, emitted with the fill copy
    when it has no trailing padding, bitfields or invariant). Since the arm
    must come back at the same length, every function that takes a flexible
    struct now ensures its tail length is unchanged: a C object keeps its
    size. A callee that may store through the arm reopens the enclosing
    struct for writing, so its value is rebuilt from the arm's new value
    rather than assumed unchanged. This also works through an owned pointer,
    and for a pointer that stands for the arm -- `b = &r->c->bm`, or one a
    getter returns with `_ensures(return == &r->c->bm)` -- which is now lent
    the way `&r->c->bm` is (`union_flex_lend`, `union_flex_lend_bad`).
103. **Copying a struct whose tag names its union's live member.** Reading a
    whole struct read each union through its first member, so a copy needed
    that member to be live whatever the tag said. When the struct's
    `_refine` ties a union field to a tag field that precedes it -- clauses
    of the form `this.k != K || this.u.m._active` (or `k == K ==> ...`) for
    each case, and `this.k == K || ...` (or `k != K ==> ...`) for the member
    every other tag uses -- the reader now reads the tag first and then the
    member it names, and requires only what the `_refine` says. `K` may be
    an integer literal or an enumerator. Without a clause for the remaining
    tags, they use the first member, which must then be live
    (`union_tag_copy`, `union_tag_copy_bad`).
104. **A result satisfies its type's refinements.** A function whose return
    type carries a pure `_refine` -- a refined scalar typedef, or a struct
    returned by value with a `_refine` on its declaration or on its fields --
    promised nothing about the result, so a caller could not use the
    refinement and the body never had to establish it. The refinements are
    now stated in the `ensures`, with `this` bound to the result: the body
    proves them at its `return`s and the caller is given them. A clause that
    has no translation at the result is left out rather than costing the
    function its contract (`return_refine`, `return_refine_bad`,
    `union_tag_return_bad`; `union_tag_copy` now also reads through a
    returned copy).
105. **What a struct owns satisfies its type's refinements.** A `_refine` on a
    struct, or on a struct embedded in it, was stated for a parameter's
    pointee but not for an object reached through an owned pointer, so
    `r->c->lead` could not be read through the member its tag names. A struct
    with such refinements now has `struct_X__deep_refine` -- its own
    `_refine` and the deep refinement of each embedded struct -- and the
    value an owned pointer to it holds in the `_own` spec is refined by it,
    as an owned `_array`'s extent already is by the field's `_refine`. A
    reader gets it with the ownership; a write has to keep it, and is
    checked when the ownership is gathered back (`own_target_refine`,
    `own_target_refine_bad`).
106. **A refinement that is just `u.m._active` is kept.** Splitting a
    `_refine` into its conjuncts peeled value attributes off each clause, so
    a clause that was nothing but `this.u.m._active` became `this.u` -- a
    union, not a proposition -- and the struct's whole `_refine` was dropped
    without a diagnostic, from contracts and from `struct_X__refine` alike.
    The attribute now stays on the clause, which says which member is live
    (`anon_union_refine`, `anon_union_refine_bad`).
107. **By-value bit-field initializers.** Designators name source fields,
    not the synthetic storage unit. Start the unit at an unspecified value
    and apply the field-store bit updates to each named member, using zero
    for omitted members. An explicitly false flag does not imply a zero
    storage byte (`bitfield_init_padding_bad`). This does not publish new
    bit-field constants for static objects.
108. **Reading an object that arrived in pieces.** `$scattered(struct T) $(p)`
    made the body's writes fill `*p` by address, but a read of a field the
    body had not written still focused the whole object, which needs every
    field to hold a value -- so a handler could not read a wrapper whose
    submitter left one field unwritten, even with the other fields' cells in
    hand. A read of any field of a `$scattered` object now goes by address
    to that field's own points-to, which the contract or the author's ghost
    step must hold with a value; a field that is storage, or that nothing
    holds, is still rejected (`scattered_read_uninit`,
    `scattered_read_no_cell`). `$scattered` of a struct-typed field of an
    object that is itself `$scattered` -- `$scattered(struct S) $(&p->f)` --
    marks the field as in pieces inside it, as a write would have, so
    `p->f.g` is read by address too, where it was refused as a read of a
    field that had not been written (`scattered_read`). An object that is
    not `$scattered` is read as before.
109. **Filling an object reached through a loaded pointer.** A pointer local
    declared `NULL` and then loaded exactly once from a field or through a
    pointer (`h = NULL; ... h = b->h;`) was not given a storage snapshot,
    because only a call's result was: a `$scattered` hint on it found
    nothing to fill by address, and every write focused the whole object.
    When a later `$scattered` hint names such a local, the load is now the
    one assignment the snapshot stands for, exactly as a call result is --
    one assignment between the `NULL` and the hint and none after, and the
    only such hint in the body. The load and the hint sit either both at the
    top level of the body, or both in the same arm of a conditional or the
    same block a `goto` was lowered into (as when the fill follows a failed
    status check); a nested snapshot covers that block only. Each use
    asserts that the local still holds the snapshot, which F* checks;
    nothing is assumed. A second load, a load in only one arm with the hint
    outside it, a reassignment after the hint, a load and hint in a loop
    body, or a second hint after the block that holds the load gets no
    snapshot and fails in F* as before (`scatter_member_load_twice`,
    `scatter_member_load_branch`, `scatter_member_load_retarget`,
    `scatter_member_load_loop`, `scatter_member_load_after_block`). The fill
    has a new closing form, `$released(struct T) $(p)`: the author's own
    step has given the written fields' values up and gathered the storage,
    and the emitter forgets the object -- no code, no new facts. Pieces the
    step leaves behind are rejected by Pulse
    (`scatter_released_leftover`), and `$released` of an object the body is
    not filling is an emitter error (`scatter_released_unscattered`).
    `$gathered` now resolves a snapshot local the same way, and a join frame
    over a slot named for an address rather than a variable -- such a
    snapshot -- binds its value under a fresh name where it used to emit a
    binder that was not an identifier (`scatter_member_load`,
    `scatter_gathered_join`).
110. **A constant fill of a whole overlay union.** `memset(p, c, sizeof(*p))`
    with a nonzero `c` over a structure models the structure as held
    uninitialized, because the bytes need not encode any value of it. An
    `_overlay` union is different: its value *is* its bytes, so the fill
    leaves exactly `filled n c` (`Pulse.Lib.C.Palow.Bytes`: `n` bytes of `c`,
    with no provenance), and the object must be held whole before it. The
    emitter unfolds the union's points-to, calls `memset_fill`, and folds it
    back at the filled bytes. Which member is live is forgotten; a later read
    of a member decodes the filled bytes like any other overlay read, and a
    pointer member is readable only if the bytes are shown to encode one.
    `Machine.memset_fill` is a new trusted primitive beside `memset_zero`,
    justified the same way: C's `memset(dst, c, n)` sets each of the `n`
    bytes at `dst` to `(unsigned char)c` (C11 7.24.6.1), and an integer store
    carries no provenance. The case that motivates it is a debug poison fill
    of a whole object before it is released, so that stale contents are not
    reused; one codebase PAL is applied to has eight of them, all whole-object
    fills with a constant pattern. `test/memset_fill_overlay` fills, states
    the exact bytes, and fills before a release; `test/memset_fill_overlay_bad`
    reads the old value back after the fill and is rejected at that read.
    A non-overlay union is still rejected (`a nonzero memset of union ...`).

111. **Filling an array element whose storage came by ghost steps.** A
    `_plain` pointer local assigned an element's address (`q = &b->slots[i];`)
    got no storage snapshot, so `$unfold-uninit` on it made no slot: a
    literal stored through it was a `write`, not a `write_uninit`, and one
    split into per-field stores (a struct holding an overlay) focused each
    field of a value the element did not have. When the next statement that
    is not a ghost step is a `$unfold-uninit` naming the local -- ghost steps
    of the author's, which bring the element's storage to `q`, may come
    between -- the assignment is now the one the snapshot stands for, as a
    call result's is, and the stores initialise the element. A whole literal
    stored to such noted storage before any field of it is written is a
    `write_uninit` too. Every use still asserts that the local holds the
    snapshot. `$released(struct T) $(q)` also closes an object noted this
    way once it has been written whole: an author's step has taken the
    value, and the emitter stops carrying it into a later join's frame.
    Nothing is emitted or assumed; storage for another element is rejected
    by Pulse (`native_struct_elem_literal_bad`), and so is a value that
    `$released` leaves in the context (`native_struct_elem_released_bad`).
    An element of an array the body itself owns keeps its focus as before
    (`arrayptr_ref`). `native_struct_elem_literal` covers both literal forms.

112. **Reading in pieces through a cleared parameter or a cast load.** Two
    pointers a `$scattered` hint names got no storage snapshot, so the hint
    was dropped and every read focused the whole object, which an object
    held in pieces with a field never written cannot give. A pointer
    parameter the body assigns somewhere (`p = NULL;` once it is done with
    it) is a local of its own; when exactly one `$scattered` hint at the top
    level of the body names it, and nothing before the hint assigns it or
    takes its address, the snapshot is of the value the caller passed. A
    pointer local loaded once under a pointer cast from a pointer-typed field
    or through a pointer (`p = (struct T *)m->ctx;`) is treated like the
    load without a cast of item 106. As before, each use asserts that the
    local still holds the snapshot, which F* checks, and nothing is assumed:
    a read through the parameter after it is retargeted is rejected at that
    assertion (`scatter_param_rebound_use_bad`). The snapshot is of the
    pointer only. The hint's type picks the field offsets, so a cast to a
    type the pieces were not laid out for fails in Pulse at the first field
    the pieces do not hold (`scatter_cast_load_retype_bad`). A cast over a
    load that is not of a pointer gets no snapshot. `scatter_param_rebound`
    and `scatter_cast_load` read a field of a record whose other field was
    never written, and both were refused at cfd54a4.

113. **A ghost step between a call's arguments and the call.** A
    `_ghost_stmt` runs before its statement, so a ghost step that consumes
    what an argument reads -- a lend taking away the points-to `f(p, *p)`
    reads -- had nowhere to go but a C change hoisting the arguments into
    locals. `_ghost_stmt(pal_at_call S)` emits `S` inside the translation of
    the next statement's outermost direct call, after every argument has been
    evaluated and immediately before the call, with each `$arg(k)` replaced
    by the term passed as the `k`-th argument. Those terms are values -- a
    name an argument's evaluation bound, or a pure term over such names -- so
    nothing is evaluated twice, and a call among the arguments runs before
    `S` (`at_call_nested_bad`). `S` is author Pulse that F* checks like any
    other ghost statement; the hint only moves it. It is taken by the call
    whose callee is the statement's outermost one, so a call nested in an
    argument never sees it. A hint before anything but `f(...);`,
    `x = f(...);`, `T x = f(...);` or `return f(...);` -- a condition, a
    `switch`, a short-circuit or `?:` operand, a label, an indirect or
    `_pure` call -- is an error, as are an unused hint, a second pending one,
    and `$arg` out of range or outside a hint (`at_call_weaken`,
    `at_call_plain_bad`, `at_call_hint_bad`).
114. **Interfaces only where they are used, and cycles through divergent
    functions.** Item 12 gave every function a `.fsti`. Checking an
    implementation checks its interface with it, so a separate check of the
    interface is there only for the modules that depend on it -- and with no
    caller it is an F\* run that loads the whole model to prove nothing new,
    about 0.5s each. Most functions in the test suite have no caller, and
    those runs were about 15% of its verification time. An interface is now
    written only when some other generated module names it
    (`drop_unused_interfaces`). Hand-written code that wants a function with
    no caller in the translation names its implementation module instead.

    A divergent function is now split in two: its declaration alone in
    `Func_f.fsti`, and its body in `FuncImpl_f.fst`. A caller depends only on
    the declaration, so a cycle through a divergent function is no cycle for
    F\*, and mutually recursive divergent functions translate. A call cycle
    among functions that would otherwise terminate makes them divergent
    rather than being refused: with no `_decreases`, nothing promised they
    terminate. A function that terminates keeps `Func_f.fst` with its
    interface, so F\* still forbids it a cycle, which is the termination
    check. Only a function with a `_decreases` on a cycle through another
    function still has the call that closes it refused. The two halves are
    not tied together by F\* the way an interface and its implementation are,
    but both are written from the one signature string. The declaration, too,
    is written only when used; a body that calls itself opens it
    (`test/mutual_recursion`).
115. **A `_pure` function's refinements are in its `Pure` type.** A `_refine`
    on a parameter, written there or on its typedef, was dropped from the F\*
    signature. For a function with no body that signature is an `assume val`,
    so its `ensures` was assumed of arguments the author had excluded, which
    can be `false` (#665). The clauses are now the first conjuncts of the
    `requires`, and the refinements of the result's type are in the
    `ensures`. With no body and something promised, the invariants of a
    struct passed by value are required too, and a refinement a term cannot
    require makes the function an ordinary one; where that one's contract
    would lose it as well (refined elements of an array field) it is an error. A function with a body does not require
    the struct's invariants: it is checked without them, and may be what they
    are written with. Also, `_plain _refine(p) T x` lost `p` for every
    function, because the clause sits below the `_plain`; it is written on
    the parameter, so it is stated (`pure_refine`, `pure_refine_bad`,
    `pure_refine_diag`).
116. **A block's locals end with the block.** The frontend splices a plain
    block, a `for` header and a `switch` case into the statement list around
    them, and the emitter released a local where that list ended, so a
    pointer to a block's local could be read after the block. The frontend
    now marks the end of such a local's scope (`StmtT::ScopeEnd`): where its
    block falls through, before a `goto` out of it, and before the copy of a
    `for`'s increment at a `continue`. `return`, `break` and the end of a
    list release what is left, as before. The emitter gives the storage back
    at the marker and keeps the slot as ended: positions into the slots stay
    valid, joins compare only what is still live, and an alias of an ended
    local is refused by name.

    Only a local whose address is taken is marked. Nothing can reach the others once their name is out of scope, so
    releasing them later is not observable, and their translation is
    unchanged (`test/block_local_dangling_diag`, `test/block_local_addr`).
117. **A `void *` the specification is silent about is not left unchanged.**
    A function with no body and no contract gets its specification from its
    parameter types, and a `void *` says nothing there: the specification
    was `emp` to `emp`, and a caller kept the value `memcpy(&a, &b, 4)` had
    just replaced (#702). A call that passes such a parameter anything but
    `NULL` is now an error. The generated declaration requires the pointer
    to be null as well, so a use the call site does not see, such as one
    through a function pointer, has a precondition to prove. A function with
    a checked body is no exception: `void g(void *d) { fill(d); }` is refused
    in `g`, since `g`'s callers would be misled in turn. `memcpy` and
    `memmove` of one object of one type are rewritten to `*d = *s` before
    anything asks what a body writes, so joins, loops and labels see an
    ordinary assignment. Between two arrays of one type they are
    `array_copy` (`Palow.Local`), whose result is the term `seq_copy` and
    not an `exists*`, which a join would lose; into storage not yet written
    they are `array_copy_maybe` (item 81) at any element type
    (`memcpy_object`, `memcpy_object_bad`, `void_ptr_write_diag`).
118. **A `_refine_value` on a struct is an existential.** One written on a
    parameter binds an implicit of the contract, but one on a struct's
    declaration or field was collected and then dropped by every consumer, so
    `struct _refine_value(uint32_t v, v == this.n && v < 5) S` promised
    nothing (#704). Each is now the clause `_exists(T v, p)`, made once
    (`Typedefs::value_clause`) and handed to the code that carries a
    `_refine`: contracts at both ends, the record's field types, the
    `seq_forall` of an array's elements, a returned value, a `Pure` type, and
    -- for these clauses only -- a mutable global. A `v == e` conjunct
    eliminates the binder, as for any `_exists`. An ownership clause is
    `exists* v. ...`, a conjunct of its own beside the points-to. The binder
    is renamed if `this` stands for a parameter of the same name.

    What a `_refine_value` on a pointer parameter's target says is about the
    pointee, not about the pointer, and is stated of the pointee's value.

    Not every place can carry a clause. `unstated` walks the type of each
    value a contract holds and finds a refinement nothing states -- the
    target of an owned pointer field where the ownership predicate has no
    refinement, a flexible array member -- and that is an error. Bit-fields
    lost their annotations in the frontend; a refined one is now refused,
    whichever annotation it has (`refine_value_struct`,
    `refine_value_struct_bad`, `refine_value_struct_diag`).
119. **A refinement on part of a value is a clause of the whole.** The
    `_refine` on the elements of an array field, on a union member and on a
    mutable global was dropped in silence, so a body could break it and a
    caller was not told of it (#709). `part_clauses` now writes it as a
    clause of the struct or union that holds the part: `_forall(_specint k,
    0 <= k && k < N ==> P(this.a[k]))` for an array, `this.m._active ==>
    P(this.m)` for a union, nested as the types are. `decl_clauses` hands
    these out next to the clauses written on the declaration, so every
    consumer of those carries them. The quantifier is over `_specint`: with a
    `size_t`, F\* does not instantiate it for a read at a constant index. The
    rows of a multidimensional array are one sequence, so its clause is about
    `this.a[0][k]` for every `k` in it.

    A conjunct about storage that a pointer in the part reaches
    (`this._length`, `*this.p`, `_allocated`) is left out, since a part does
    not own it. A clause with no such spelling is refused through `unstated`:
    on a flexible array member, a member of an `_overlay` union, a row of a
    multidimensional array, or one that is ownership. An immutable global is
    a constant that no contract owns, and a plain `_refine` on it is still
    not stated (`refine_parts`, `refine_parts_bad`, `refine_parts_diag`).
120. **`*(b + i)` on an array is `b[i]`.** An array is owned as a sequence, so
    an element has to be focused out of it before it can be read or written.
    A subscript did that, but the same access spelled as a dereference went to
    the address directly and failed in F\* with a bare Error 228 (#710).
    `deref_cell` rewrites `*b`, `*(b + i)`, `(b + i)->f` and `&*b` to the
    subscript, for an allocated block and an array parameter. It does so only
    if the access is at the element type: through a cast it is another access
    (`array_deref_add`, `array_deref_add_bad`).
121. **A function with no body and no contract may write what its
    specification does not own.** Its specification is made from its
    parameter types, and owns what they point at, but C lets it write more
    (#608). Unless it says something of itself (`_requires`, `_ensures`,
    `_pure`, a `_refine` on a parameter or the result) or is a function of
    the C standard library with no function pointer in reach (C specifies
    it, C11 7.1.4: a name of Annex B that clang knows as the library's, with
    its type, in a hosted program and from a system header; `library_fn`,
    `isCLibrary`), it now holds every global the file writes, as a body that
    names each would (the grants close over callers as before, and over a
    contract-less body `--only-function` leaves out), and gives each back at
    a new value. A call to it is refused when it may write memory no
    specification owns: `Reach` walks a parameter's type as
    `collect_own_items` builds `_own`, and each written global's, `void *`
    included, for the first pointer to non-`const` whose target nothing
    follows. For any function with no contract, the library's too,
    `Body::around` walks an argument's place up through first members and
    array elements for an object larger than the one it points at, directly,
    through an alias or at a call through a function pointer whose
    specification is such a function's (typedefs resolved); `hands_on` closes
    this over bodies that let a pointer parameter escape: store it, or a
    pointer derived from it, anywhere, pass it to a call but to a function
    with a contract, a pointer to `const` or a body that keeps it, or pass it
    through a function pointer. The `const`s
    along each pointer chain come from the frontend
    (`FnArg::const_pointees`, `TranslationUnit::global_consts`, and a union
    member's as a struct field's). A `NULL` argument is not refused, and the
    generated declaration requires such a parameter but an `_out` one to be
    `NULL` (`False` if it is not a pointer), for a use the call site does
    not see. `void *` and incomplete pointees reached from a parameter and
    addresses passed as integers are left to the checks of untyped memory
    (`extern_callee_globals`, `extern_callee_globals_selected`,
    `extern_callee_reach`, `extern_callee_reach_diag`,
    `extern_callee_global_diag`, `extern_callee_global_field_diag`,
    `extern_callee_global_void_diag`, `extern_callee_system_diag`,
    `extern_callee_freestanding_diag`).
