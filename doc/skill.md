---
name: pal-proving
description: Verify C code with PAL (Proof Annotated Language for C), which compiles annotated C into F*/Pulse. Use when verifying C code using PAL. This guide covers spec writing idioms as well as tips on how to progress stuck proofs.
---

# Proving C with PAL (Proof Annotated Language for C) + F*/Pulse

A high-level guide for adding and verifying proof annotations on C code using
PAL → F*/Pulse. It covers **compiling/verifying**, **writing specs** (ownership
first, then functional contracts), and the **proving idioms** that recur once
you move past trivial functions. 

All examples below use a neutral running type — a dynamic-array "container":

```c
typedef struct CONTAINER {
    _array ELEM* Elems;     // points into Inline OR a heap allocation
    uint32_t     Count;     // number of live elements (used length)
    uint32_t     Capacity;  // allocated length
    ELEM         Inline[N]; // inline small-vector storage
} CONTAINER;
```

Substitute your own struct, fields, and helper-module names throughout. The
conventions (`Helpers_X.fst`, `obj_inv`, `loop_inv`, `struct_inv`, …) are just
naming suggestions.

---

## 1. Toolchain layout

- **PAL binary**: `${PAL_DIR}/target/release/pal`. The PAL repo is typically a
  sibling clone, *not* a submodule. Set `PAL_DIR` before any make/verify command.
- **Translator role**: PAL parses annotated C and emits one F* module per
  declaration into the output directory (e.g. `build/pal-core/`):
  `Func_X.fst{,i}` per function, `Struct_X.fst` / `Union_X.fst` per aggregate,
  `Global_X.fst` per global, `Funcptr_X.fst` for a function whose address is
  taken, `Let_X.fst` / `Type_X.fst` for `_let` / `_type` declarations, plus the
  `TranslationErrors.fst` sentinel (it fails to verify if PAL reported any
  translation error).
- **Memory model**: PAL emits code against the **Palow** model: memory is bytes
  at addresses, every C pointer is a `ptr`, and ownership is a typed points-to
  predicate per C type (`int32_t_pts_to p perm v`, `struct_X_pts_to p perm v`,
  `array_pts_to …`). Read `palow.md` in the PAL repo for the design; the
  library is `pulse/Pulse.Lib.C.Palow*.fst{,i}`.
- **Pulse**: F*'s separation-logic DSL (`#lang-pulse`). All ownership/heap
  reasoning runs in Pulse; pure math is plain F*.
- **Hand-authored helpers**: put your Pulse proof lemmas/ghost fns in a
  `Helpers_<MODULE>.fst` next to the generated output (e.g. under
  `src/core/proofs/`). The build picks them up via a proofs include dir. Prefer
  this over `_inline_pulse(...)` blobs in the C file — easier to edit, reuse,
  and re-verify. Helper names appear in goals and error messages, so keep them
  small and descriptive (`struct_inv`, `loop_inv`, `foo_fold`). A helper can
  name generated modules (`open Struct_container`) as long as it does not
  create a dependency cycle. `ArrayFill` has only the array fill/read helpers
  the translation itself names, so a helper that calls one must also have it
  named in the C file, e.g. in an `_include_pulse` block.

## 2. Build / verify commands

```bash
# Regenerate F* from annotated C
PAL_DIR=/path/to/pal /path/to/pal/target/release/pal \
  -I <public-include-dir> -I <internal-include-dir> \
  --outdir build/pal-core src/.../<file>.c

# Verify a single F* file (fast iteration loop)
PAL_DIR=/path/to/pal scripts/fstar.sh \
  --cache_checked_modules --cache_dir build/pal-core/_cache \
  --already_cached Prims,FStar,Pulse.Nolib,Pulse.Class,Pulse.Lib,PulseCore \
  --include build/pal-core --include <proofs-dir> \
  build/pal-core/Func_<Name>.fst

# Verify one file through the dependency-aware Makefile (same cache as full build)
PAL_DIR=/path/to/pal make -f scripts/verify.mk \
  build/pal-core/_cache/Func_<Name>.fst.checked

# Full translate + verify
PAL_DIR=/path/to/pal make            # or: make -j$(nproc) verify; stops at first error
PAL_DIR=/path/to/pal make translate  # translation only

# Full translate and verify beyond the first error
PAL_DIR=/path/to/pal make -k


```

**Fast iteration loop.** Edit the C file or a `Helpers_*.fst`, run
`make translate` (PAL re-runs only if a tracked C file changed — `touch` the C
file to force), then delete the specific `.checked` file under
`build/pal-core/_cache/` and re-run the single-file verify. This is far faster
than a full `make verify`: F*'s dep graph only re-checks the requested module
and any dependency whose `.checked` is missing.

**Cache invalidation.** When iterating on a helper `.fst`, delete its `.checked`
file **plus** any downstream func `.checked` files in `build/pal-core/_cache/` —
otherwise stale caches mask your changes.

**Single-file limit.** Some F* runner wrappers accept only ONE file per
invocation when `--ext fly_deps` is on. Verify each file with a separate call.

## 3. Ideal workflow

### 3.1 Understanding the problem
First, understand the C code you are analyzing and the properties you want to prove about it. Ask the user if needed for clarification on whether the target is memory safety or full functional correctness.
### 3.2 Phase 1: Translation
Next, having identified the target of verification, first use PAL to only translate the relevant C code into F*. Anything PAL cannot translate faithfully is reported as an **error** naming the construct (and the function's contract or body it affects); PAL never silently weakens a contract. To survey everything at once, run with `--palow-permissive`, which turns those errors into comments in the generated code. Report the untranslated constructs to the user before beginning any verification work.

### 3.3 Phase 2: Verification
Next, analyze the verification target function by function. Identify the easiest entry point and narrow down the scope of the verification to that function first. Functions that operate on complex data structures such as structs and unions often require invariants on these structures first. Add these invariants using the appropriate annotation syntax before starting with verifying the function.
When verifying a function, start with the simplest spec and gradually increase the complexity as you gain confidence in the proof. Latter parts of the guide give information on writing good specifications and guidelines for progressing the proof by defining and applying helper lemmas.

### 3.4 Extremely Important Guidelines
- DO NOT MODIFY THE C CODE UNLESS EXPLICITLY ASKED: Our goal is to verify the C code as is. Therefore, do not change the C code for verification unless the user explicitly asks. Adding annotations in the C code for verification purposes is fine, but changing the actual logic is not.
- BE AWARE OF BUGS: Often times verification might be stalled due to bugs in PAL or Pulse. In these cases STOP and report the error to the user instead of struggling ahead and devising work arounds.


## 4. Writing Specifications
Stating the correctness of C code involves stating the specification for functions as annotations in the C code. These annotations encode the pre and postconditions for the functions. Additionally, PAL annotations can also be used to state invariants on data types such as structs, unions, typedefs etc. Finally, all loops in the C code need to be annotated with appropriate loop invariants (covered in [§6](#6-loops-invariants-ensures-and-break)). For the full annotation reference — contracts, ownership, refinements, ghost code — see `doc/pal_surface_syntax.md` in the PAL repo.

### 4.1 Differentiating between raw pointers and arrays
The first step in writing specifications is to distinguish array pointers from single-element pointers: PAL treats every `T*` as pointing at one object by default, so tag array parameters with `_array` (a whole array) or `_arrayptr` (a pointer into one). A single object is owned by `T_pts_to p perm v`; an array by `array_pts_to T_repr <elem size> (SizeT.v T_alignof) p perm s` where `s : Seq.seq T`, and `x._length` in a spec is `Seq.length s`. See `palow.md` in the PAL repo for the representation; the PAL tests `test/arrayptrs` and `test/array_test` are worked examples.

The second step can be either to add the type invariants or to write the function specifications. Suppose the module under consideration heavily involves passing around and modifying a complex data structure then first write the invariant for that data structure. Both of these involve writing accompanying Pulse code. First, we take a look at best practices for writing such code.

### 4.2 Writing Pulse code used in function definitions
Writing specifications often involves writing pure Pulse code for definitions and possible accompanying unfolding and folding lemmas. These definitions and accompanying lemmas must be stated in a separate helper file.

The vocabulary to build from is what PAL generates for your types (§5.2): `struct_X` is an F* record with one `fld_<name>` per field, `struct_X_pts_to a p v` owns the bytes of a `struct X` at `a` holding `v`, and for a struct with owned pointer fields `struct_X_own v p o` owns what those pointers reach (`o : struct_X_own_spec`). Pointers are `ptr`; use `is_null`, `+!` and `unless_null p P` (P holds unless `p` is null).

Every custom slprop definition that you add needs to either be declared auto unfold or have associated unfolding and folding lemmas. Use `[@@pulse_unfold]` / `[@@pulse_eager_unfold]` tags
for slprop definitions you want Pulse to silently unfold at use sites.
Without one of these, reads such as `obj->Count > 0` fail with
**Error 228** because the opaque slprop hides the `struct_X_pts_to` the read
needs.

However, sometimes making definitions auto unfold can lead to performance issues or make the proof more difficult to manage. In such cases, it might be better to explicitly unfold the slprop at specific points in the code. An example:

```fst
let container_inv (a: ptr) (v: struct_container) (s: Seq.seq struct_elem) : slprop =
  struct_container_pts_to a 1.0R v **
  array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) v.fld_Elems 1.0R s **
  pure (UInt32.v v.fld_Count <= Seq.length s /\ Seq.length s == UInt32.v v.fld_Capacity)

ghost fn container_inv_unfold (a: ptr) (#v: struct_container) (#s: Seq.seq struct_elem)
  requires container_inv a v s
  ensures  struct_container_pts_to a 1.0R v **
           array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) v.fld_Elems 1.0R s **
           pure (UInt32.v v.fld_Count <= Seq.length s /\ Seq.length s == UInt32.v v.fld_Capacity)
{ unfold (container_inv a v s) }

ghost fn container_inv_fold (a: ptr) (#v: struct_container) (#s: Seq.seq struct_elem)
  requires struct_container_pts_to a 1.0R v **
           array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) v.fld_Elems 1.0R s **
           pure (UInt32.v v.fld_Count <= Seq.length s /\ Seq.length s == UInt32.v v.fld_Capacity)
  ensures  container_inv a v s
{ fold (container_inv a v s) }
```

Copy the exact predicate spellings (element size, `_repr`, `_alignof`) from a generated `.fsti` rather than writing them from memory.

### 4.3 Writing struct invariants
When writing struct invariants, first deeply understand the logical invariant that should hold. Search for the strongest property that is maintained by all the functions. This property may have some pure components and some ownership information. Define these components separately and then define a final slprop combining these two parts. Finally associate the invariant with the data type by using the `_refine` annotation. For the `_refine` family (`_refine`, `_refine_always`, `_refine_uninit`, `_refine_value`) and exactly where the predicate fires, see the *Refinements for data types* section of `doc/pal_surface_syntax.md` in the PAL repo; the PAL tests `test/refine_typedef_pred` and `test/refine_always` are worked examples.

Where a refinement goes matters:

- A **pure refinement on a field** (`_refine(this > 0) int32_t n;`) becomes part of the field's type in the generated record (`fld_n: (v: Int32.t { … })`), so it holds of every value of the struct, everywhere — and every write to the field must prove it.
- An **ownership refinement on a field** (`_refine((_slprop) _inline_pulse(…)) T *f;`) cannot live in a type, so PAL states it in the contract of every function whose parameter or result is, or points at, the struct. A function-pointer field carrying its own `Pulse.Lib.C.Palow.FnPtr.is_valid $(this) …` is how a dispatch table becomes callable (`test/fnptr_spec`, `test/ghost_fnptr`).
- A refinement on the **struct or typedef** itself (`struct _refine(…) S`) is re-attached at every use site of the type.

### 4.4 Annotations for functions
The last step in adding specs is to add each function's pre- and post-conditions. By default PAL requires full ownership of every pointer argument's target and returns it; override that per-argument when the default is too strong: `_consumes` (require ownership but do **not** return it), `_out` (require only *uninitialized* storage — `T_pts_to_uninit p` — and return it initialized), `const T *` (any permission, preserved), or `_plain` (emit no ownership at all). For pointer results and parameters, `_nullable` wraps the ownership in `unless_null p (…)` and `_allocated` adds the `freeable p n` that `free` needs. See the *Annotating function arguments* section of `doc/pal_surface_syntax.md` in the PAL repo; in the PAL repo, `test/out_param` exercises `_out` and `test/refine_typedef_pred` uses `_plain`.
With `_plain`, supply the argument's contract yourself via the `_requires` and `_ensures` annotations, e.g. `_preserves(_inline_pulse(int32_t_pts_to $(q) 1.0R 0l))`.

### 4.5 Importance of readable specification
A good specification is not just the most precise one but also a readable and accessible one. To that end, never use numeric constants directly in the specifications. Instead use named constants to express the maximum values for each type. These are easily available in F* as well as in the header exported by PAL.


## 5. Progressing the Proof
PAL is an automated tool and ideally proofs should be generated automatically. However, in many cases, manual intervention is often required to guide the proof. Remember that proving is an iterative process and may require changing the approach or adding more detailed specifications.

To manually help along the proof, you can
(1) define additional lemmas and apply them by using `_ghost_stmt(...)` in the C function body,
(2) insert the right asserts and
(3) do manual rewrites using `_ghost_stmt(rewrite x as y)`.
Doing any of this requires understanding the methods PAL provides for referring to the variables in the code. (`_ghost_stmt` and `_ghost_arg` are defined in the *Ghost code* section of `doc/pal_surface_syntax.md` in the PAL repo.)

> **⚠️ `_ghost_stmt` is ghost-only — it must NEVER perform effectful code.**
> A `_ghost_stmt(...)` may only contain **ghost functions, pure functions, ghost
> updates, or lemmas**. It must not mutate memory, allocate, perform I/O, or run
> any other computationally effectful operation. Ghost code is erased and cannot
> change the running program's state; using it to do so is unsound.
>
> **Not allowed** — here `force_zero` is an *effectful* fn (it writes memory),
> so invoking it from a `_ghost_stmt` is an unsound misuse:
>
> ```c
> _include_pulse(ForceZero,
>   fn force_zero (p: ptr) (#v: erased Int32.t)
>     requires int32_t_pts_to p 1.0R v
>     ensures  int32_t_pts_to p 1.0R 0l
>   {
>     int32_t_write p 0l;
>   }
> )
>
> int ghost_write_unsound(int *p)
>     _ensures(return == 0)
> {
>     _ghost_stmt(ForceZero.force_zero $(p));   // ❌ effectful mutation in ghost code
>     return *p;
> }
> ```

### 5.1 Antiquotation inside `_inline_pulse(...)`
For the full antiquotation reference see the **Antiquotation** section of `doc/pal_surface_syntax.md` in the PAL repo. The forms you will use most:

- `$(e)` — the *value* of the C expression `e`. For a parameter that is `var_e`; for a local, PAL reads the local first and substitutes the result. `$(p)` of a pointer is the `ptr`, so `int32_t_pts_to $(p) 1.0R v` talks about what `p` points at.
- `$&(x)` — the *address* of the C lvalue `x`. Use it to talk about a local's own storage (`uint32_t_pts_to $&(n) 1.0R v`) or a field's (`$&(s->len)`).
- `$(this)` — the value being refined, inside a `_refine`.
- `$type(T)` / `$field(T::f)` — the generated F* type for a C type, and a field accessor.
- `$unfold(T)` / `$fold(T)` — the name of the ghost step that opens a struct into its fields / closes it again (Palow's `struct_T_scatter` / `struct_T_gather`), e.g. `_ghost_stmt($unfold(my_pair) $(p))`. Rarely needed: PAL focuses on a field around each access itself.
- `$scattered(struct T) $(p)` / `$gathered(struct T) $(p)` — tell PAL that your own ghost step has taken the object apart / put it back, so its field-by-field initialisation tracking stays in sync (`test/nested_scatter`).
- `$released(struct T) $(p)` — the other close: your ghost step has given the written fields' values up and gathered the storage back (e.g. to hand it on as raw bytes); PAL forgets the object and emits nothing. It also closes an object a `$unfold-uninit` noted once the body has written it whole and your step has taken the value, so a later join does not ask for it. A `_plain` pointer local set to an element's address (`q = &b->slots[i];`) is filled by address when the next non-ghost statement is `$unfold-uninit` naming it; your ghost steps bringing the element's storage to `q` may sit between (`test/native_struct_elem_literal`). A pointer local set to `NULL` and then loaded once (`h = b->h;`) before a `$scattered` hint is filled by address too, when the load and the hint are both at the top level or both in the same `if` arm / `goto` block (not a loop body), and that is the only `$scattered` hint on it (`test/scatter_member_load`). One set to `NULL` and then once from a call (`h = get(c);`) is too, wherever the `$scattered` hint after the call sits, for instance in one arm of a later `if` or `switch` (`test/scatter_call_null`, `test/scatter_call_null_reject`).

Pulse ghost-fn body syntax you will write inside `_ghost_stmt(...)`:

- `let x = e;` (statement form, semicolon, **not** `let x = e in`).
- `fold (P args)` / `unfold (P args)` — must include args, not a bare name.
- `rewrite slprop1 as slprop2` — spatial rewrite using a `pure` equality already
  in scope; `with v. rewrite (P v) as (Q v)` names the value first.
- `with x. assert P` and `introduce exists* ... with ...` for explicit existentials
  (see §7).

### 5.2 Debugging a stuck proof
**From an F* error to the C line.** F* reports errors at a line of the generated
`.fst`. The nearest `// file.c:123` comment at or above that line names the C
statement or annotation it was generated from.

Whenever a proof gets stuck carefully try to debug the root issue. Often the fastest way is to work at the level of the F* file. When a proof gets stuck, try to progress the proof by adding the right assert or lemma application to the F* file. Then just rewrite the right Pulse statement in the `_ghost_stmt()` blocks in the C code.

After `make translate`, each C entity becomes one F* module. **Read them** — the C
annotation is concise, but the generated F* is what Pulse actually checks. For the complete emitted-file layout see §5 (Output Structure) of `doc/internals.md` in the PAL repo.

| Generated file | Contains |
|---|---|
| `Func_X.fst` / `.fsti` | the function body (`.fst`) and its contract (`.fsti`). Callers see only the `.fsti`. |
| `Struct_X.fst` | the record `struct_X`, its layout (`struct_X_sizeof`, `_alignof`, `_offsetof_f`), `struct_X_pts_to` / `_pts_to_uninit`, and the ghost steps between the whole and its fields (`focus_f` / `unfocus_f`, `scatter` / `gather`, `claim_uninit`, …); plus `struct_X_own` if it has owned pointer fields |
| `Union_X.fst` | the same for a union, with one view per member |
| `Global_X.fst` | the global's address `addr_var_X`, its value (if immutable) and how to acquire permission |
| `Funcptr_X.fst` | the function-pointer wrapper `func_X__fp` used with `Pulse.Lib.C.Palow.FnPtr` |

Naming conventions you will meet constantly:

- **`var_X`** — a parameter `X`'s value (an F* value; pointers are `ptr`).
- **`loc_X`** — the stack address of local `X`; the body reads it with
  `T_read loc_X` into a fresh `tmpN_X`. Its ownership is gone once `X`'s C
  block has ended.
- **`val_X`** — the erased value behind pointer parameter `X` at entry;
  **`val_X'`** the one at exit. **`perm_X`** is the permission of a `const`
  parameter; **`own_X`** the `struct_T_own_spec` of what its pointers reach.
- **`ret_X`** — the result of function `X` in its `ensures`.
- **`struct_X`, `fld_f`** — the record type for `struct X` and its field `f`.
- **`func_X`** — the generated Pulse `fn` for C function `X`.

### 5.3 Bridges for slprop "shape" mismatches
A common issue in proofs is the mismatch between the shape of the specification and the shape of the code. Ownership predicates are keyed on the *pointer term*, so two names for the same address do not match syntactically: an invariant may carry `array_pts_to … e 1.0R s` while the body needs `array_pts_to … v.fld_Elems 1.0R s`. Write a ghost step that does a single `rewrite` using the pure equality:

```fst
ghost fn bridge_e_to_v (#v: struct_container) (#e: ptr) (#s: Seq.seq struct_elem) (a: ptr)
  requires struct_container_pts_to a 1.0R v **
           array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) e 1.0R s **
           pure (v.fld_Elems == e)
  ensures  struct_container_pts_to a 1.0R v **
           array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) v.fld_Elems 1.0R s
{ rewrite (array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) e 1.0R s)
       as (array_pts_to struct_elem_repr 16 (SizeT.v struct_elem_alignof) v.fld_Elems 1.0R s) }
```

The same happens after a cast (`(T *)p`): the result is the same address under a new name, and `with v. rewrite (T_pts_to $(p) 1.0R v) as (T_pts_to $(q) 1.0R v)` moves the ownership over (`test/void_pointer`).

Avoid bridging the direction that requires Pulse to *invent* the hoisted
existential — you'll get **Error 339** ("can't infer implicit argument").
Instead fold the full loop invariant directly; its precondition gives Pulse the
names it needs.

### 5.4 What PAL does around field accesses for you

A field access `s->f` compiles to a `focus_f` (trade the struct's points-to for
the field's plus a "hole"), the read or write, and an `unfocus_f`. Writing every
field of fresh storage one by one (after `malloc`, or into an `_out` parameter)
is tracked too: PAL scatters the uninitialised object, fills each field, and
gathers it once the last one is written. You normally write none of these steps.
Elements of a `malloc`ed *array* are not tracked by field: store the whole element
first, or allocate with `calloc`.

When you *do* take an object apart in your own ghost code, tell PAL with
`$scattered(...)` / `$gathered(...)` / `$released(...)` (§5.1); otherwise the next access is
generated against a shape that is no longer in the context, and fails with
**Error 228** naming `struct_X_pts_to`.

You can add `[@@pulse_intro]` to your *own* helper lemmas to have Pulse apply them
automatically — handy for a recurring bridge, but use sparingly: too many
auto-intro lemmas slow the matcher and can fire in unintended contexts.

### 5.5 Diagnosing a failing or slow VC

When a function won't verify, **localize before you theorize**:

1. **Bisect with `assert pure (...)`.** Insert `_ghost_stmt(assert pure (P));`
   (or `assert (slprop);` in a ghost fn) at successive points. The first assert
   that fails is where your knowledge and Pulse's diverge; the last that passes
   tells you what is still in scope. This pinpoints *which* invariant conjunct is
   lost and *where*.
2. **Split a conjunctive goal.** If the failing VC is `P /\ Q /\ R`, assert each
   conjunct separately to find the guilty one — the dumped goal is often a big
   conjunction whose failing part is non-obvious.
3. **Isolate with a downstream `admit()`.** Put `_ghost_stmt(admit())` *after* the
   suspect point to confirm everything *before* it verifies, then move it earlier
   to bracket the failure. Remove every admit before declaring success.
4. **Identical-looking goal and context ⇒ implicit drift, not a missing fact.**
   Re-run with `--print_full_names --print_implicits` before adding a
   single lemma — you are usually one type-ascription away.
5. **Slow, not failing? Suspect structure first.** An opaque slprop hiding a
   `pts_to`, an existential keyed on the wrong name, or a quantified
   invariant with a bad trigger. A `_forall`/`_exists` without a `_trigger`
   is left to the solver, which usually picks `SizeT.v i` and so fires on
   every `size_t` in the context; when an invariant
   `_forall(size_t b, Q(b) ==> _exists(size_t j, ...))` brings a fresh `j` per
   instance, that is a matching loop. Give such quantifiers an explicit
   trigger naming the term the proof actually goes through —
   `_forall(size_t b, _trigger(_BIT(b)), ...)`, `_trigger(a[k])` — see
   `_trigger` in `pal_surface_syntax.md`. Only after ruling those out, raise the budget —
   prefer a *target-specific* `--z3rlimit_factor` over a global bump, and
   keep it as low as still passes. Note that `--z3rlimit` does not bound
   wall time: a matching loop can run for hours while using only a few rlimit
   units. Pass `Z3_TIMEOUT_MS=<ms>` to `make` (handled by `test/verify.mk`,
   which adds `--z3cliopt timeout=<ms>`) to cancel any single Z3 query after
   that long; F* then reports an ordinary Error 19 ("The SMT query timed
   out") and continues with the rest of the module. The bound is per
   check-sat (fuel retries multiply it) and depends on machine load, so use
   it as a safety net, not as a proof budget.
6. **Flaky (passes sometimes)?** The proof is unstable — usually an
   under-constrained quantifier or a fragile trigger. Measure with `--quake 5`
   (or `--retry`), then stabilize: name intermediate facts with `assert pure
   (...)`, pin equality types, or make a hot slprop opaque so the matcher
   can't wander. A stable proof is worth more than a fast one.
7. **Read the dump structurally.** In an Error 19/228 dump the `_pure` facts are
   your hypotheses, `_if_hyp` is the active branch condition, and the goal is the
   one thing Pulse can't close — map it back to a single invariant conjunct.

### 5.6 Iterating between a caller and a callee

The generated `Func_Callee.fsti` *is* the contract every caller sees — callers
never look inside the callee body. So when a caller can't prove something about a
callee's result, **the fix is almost always in the callee's spec, not the
caller's body**:

- **Caller needs a fact the callee doesn't promise ⇒ strengthen the callee's
  `_ensures`.** Add the missing postcondition to the callee, re-verify the
  *callee* (it must actually re-establish it), then the caller gets it for free.
  Don't try to reconstruct the fact in the caller — you usually can't, because the
  callee's internals are abstracted away.
- **Callee's `_requires` is too strong for a legitimate caller ⇒ weaken it.** If a
  precondition rules out a call the caller can't satisfy (and the callee doesn't
  truly need it), relax the callee's requires rather than bending the caller.
- **Symmetric danger: an over-strong `_ensures` the callee can't actually
  re-establish.** If you strengthen a post and the *callee* now fails, you asked
  for more than the code provides — weaken back to what's true.

Iterate at the boundary: tighten/loosen one clause, re-verify the callee in
isolation (single-file loop, §2), then re-verify the caller. Treat the `.fsti` as
the negotiated interface between the two proofs.

## 6. Loops: invariants, ensures, and `break`
Adding the right loop invariants is part of both writing the specification and progressing the proof. Each loop needs to be annotated with the right loop invariant. See the *Loop invariants* section of `doc/pal_surface_syntax.md` in the PAL repo for the `_invariant` / `_ensures` loop syntax; the PAL tests `test/do_while`, `test/for_loop`, and `test/break_continue` are worked loop examples.

```
while (cond)
  _invariant(pure_or_slprop)   // one or more
  _ensures(pure_prop)          // optional: what holds after the loop
{ body }
```

Key facts:

- **PAL writes the ownership frame for you.** The emitted `invariant` binds one
  existential per live local and per parameter pointee
  (`exists* inv_i inv_acc. uint32_t_pts_to loc_i 1.0R inv_i ** …`) and then
  adds your clauses, with each C name read as its bound value (`$(i)` and a bare
  `i` both become `inv_i`). So `_live(x)` is unnecessary (it is translated to
  `True`), and an `_invariant` usually only needs the *pure* facts:
  `_invariant(i <= n && acc == i * y)`.
- **A loop that fills a `malloc`ed block** needs no clause for a later
  `free(b)`. To pass the block to an `_array` parameter or return it, say which
  cells are written: `_invariant(_forall(size_t j, j < k ==> b[j] == 0))`
  (`test/heap_loop_fill`).
- **Ownership PAL does not generate goes in an slprop invariant**:
  `_invariant(_inline_pulse(Helpers_X.loop_inv $(obj) $(i)))` — for example a
  helper predicate over an `_arrayptr` range, or your own struct invariant.
  Use `` $`name `` for an existential the invariant should quantify
  (`test/arrayptrs`).
- **Walking a pointer through an array** (`for (; *s; s++)`,
  `*d++ = *s++`) works on `_array` parameters and locals copied from them:
  PAL keeps the ownership at the array's base and adds to the invariant that
  the pointer is inside it. You state the bounds, e.g.
  `_invariant(s - _old(s) < _old(s)._length)`; in a contract `p - q` is an
  element count, and `p[k]` / `p._length` are relative to where `p` points
  (`test/array_pointer_walk`, and *Loop invariants* in
  `doc/pal_surface_syntax.md`). A callee whose `_ensures` says
  `return == s + i` returns a walked pointer of the caller's `s`
  (`test/array_walk_followups`); a `const unsigned char *` walking a `char`
  array reads elements converted.
  A walked pointer or `base + i` passed to an `_array` parameter lends the
  suffix from there (`wcscpy(dest + wcslen(dest), src)`; `test/array_walk_lend`);
  a pointer advanced in a loop condition (`while ((*d++ = *s++))`) is written
  by the loop. `_assert` may quantify over arrays (`c[m]`, `c._length`) and
  read `*s` of a walked pointer, e.g. after a loop to help the postcondition.
- **`weak_alias(old, new)`** (`__attribute__((__alias__("old")))`) gives `new`
  `old`'s contract, or verifies `old` against `new`'s when only `new` has one.
- **Word-at-a-time access** (`w = (const void *)s; *w`, `*(uint32_t *)(s + 4) = v`)
  through a walked pointer into a byte array reads/writes `W` elements as one
  little-endian integer (`word_byte W x j == x / pow2 (8*j) % 256`). State
  `pos + W <= length` and alignment (`(uintptr_t)w % 8 == 0`). A `strlen`-style
  aligned read past the end needs the word pointer declared with the trusted
  `_pal_overread` (`_pal_overread const word *w;`, `test/array_word_access`).
- **`void *` byte buffers** (`memset`, `memcpy`): `_array void *dest` is an
  array of `unsigned char`; read it in contracts as `((unsigned char *)dest)[k]`
  (`test/array_void_bytes`).
- **`memcpy`/`memmove` with no contract** copy one whole object
  (`memcpy(&a, &b, sizeof(a))`) or the first `k` elements between two arrays of
  one type (`k * sizeof(T)`); other copies are errors (`test/memcpy_object`).
  Any other undefined function without a contract cannot be passed a non-`const`
  `void *`: give it a contract.
- **Casts in contracts wrap** like C: `(size_t)-1` is `SIZE_MAX`, not `-1`.
- **`_ensures` on a loop is a pure prop** about the exit. A loop without a
  `break` exits only when `cond` is false; Pulse knows `¬cond` there, and PAL
  asserts the `_ensures` right after the loop.
- **`break`**: a `break` leaves while `cond` still holds, so Pulse loses
  `¬cond`. If the body has no nested loop, PAL mirrors the locals the
  `_ensures` names in ghost references (`gm_i`) and makes it the loop's Pulse
  `ensures`, proved at each `break` and at the normal exit. Otherwise the loop
  gets `ensures true` and the `_ensures` must follow from the invariant. The
  invariant must hold at the `break` itself. A `break`/`continue` that would
  skip the release of a local declared inside the loop body is reported as
  untranslatable; declare such locals outside the loop.

### A non-tail `if` that contains a `break`

The `break` jumps to loop exit and must re-establish the *loop invariant* at the
`break;` itself — if your invariant uses a folded helper predicate, fold it (and
any `loop_inv_fold` ghost) right before the `break`.

### Back-edge bound: fold a non-strict-counter invariant *after* the increment

If an slprop loop invariant bundles the spec existentially and carries only a
**non-strict** counter bound (e.g. it keeps `i <= len`), re-establish it *after*
the `i++`, not before:

```c
_ghost_stmt(fold (Helpers_X.inner_inv $(obj)));
i++;
_ghost_stmt(Helpers_X.loop_inv_fold $(obj) $(i));   // AFTER i++
```

Folding the invariant *before* `i++` discards the strict `i < len` fact (from the
loop condition) that you need to re-prove `i + 1 <= len` at the back-edge. Fold
with the post-increment `i` while the open spec is still explicit, and the
non-strict bound discharges directly.

## 6.5. `if` statements and the join

Pulse computes the state after an `if` itself: Palow's points-to predicates are
keyed on the address, so the two arms' slprops are matched by location and a
value that differs is joined into a `match` on the condition. You normally
annotate nothing. Consequently:

- **A pure `_ensures` on an `if` is its join.** Pulse's own join forgets the
  facts about values an arm computed (a loop inside an arm loses what its
  invariant said about the locals it moved), so state them on the `if`:
  `if (c) _ensures(p - s + n == _old(n)) { ... }`. Locals neither arm writes
  keep their values and facts; contents of arrays the arms may write are
  bound afresh.
- **An ownership `_ensures` on an `if` is emitted, and it is the join.** Use
  one when the arms establish ownership in different words that only you can
  reconcile — the typical case is a function-pointer local assigned a different
  callee in each arm, joined by an `is_valid` clause. Pulse does not frame an
  `if`'s annotation, so PAL adds the generated points-to for every live slot
  your clause does not mention. A slot counts as mentioned when the clause
  names its *address* with `$&(x)`; `$(x)` is just a read.

```c
if (use_fast)
    _ensures(_inline_pulse(
        exists* f. ptr_pts_to $&(op) 1.0R f **
                   Pulse.Lib.C.Palow.FnPtr.is_valid f true My_spec.pre My_spec.post))
{ op = fast_op; } else { op = slow_op; }
```

- **A function pointer's target is known only while nothing may have written
  it.** A plain `fp = g; fp(x)` needs no annotation. After `set(&fp)`, or in a
  loop that also assigns `fp`, PAL no longer knows the target and refuses the
  call ("whose target is not known here"). Store to `fp` again before calling,
  pass it as a pointer to `const`, or have the contract state its `is_valid`
  (`test/fnptr_known_target`, `test/fnptr_out_param`).
- **A callback parameter is called through what it holds now.** After `f = g`,
  or a call given `&f`, the call is checked against the `is_valid` of that
  value. A loop or an `if` that does not write `f` keeps its value, and so its
  validity. A loop body that writes `f` needs an `_invariant` restating the
  validity of `$(f)`; as `is_valid` is matched as a resource and the
  parameters' own copies are still owed to the postcondition, the copies it
  takes are made by hand (`unfold` and `fold` twice) and put down after
  (`drop_is_valid`). After an `if` whose arm writes `f`, an `_ensures`
  restating it does not help yet: PAL later puts down the validity it states
  with an unnamed `drop_is_valid _ _ _`, which cannot tell it from the
  parameters' own. Call through `g` or `f` in each arm instead
  (`test/fnptr_param_reassign`).
- **The join of a condition that is a call** is fine: PAL binds the call to a
  name first, which is what lets Pulse reduce the `match` inside each arm.
- **A `match cond with | true -> … | false -> …` that a later step cannot
  see through** (Error 228 with the match visible in the context) usually
  means *your* helper predicate took different arguments in the two arms. Give
  the arms the same shape — fold the same helper with the same arguments at the
  end of both — or state the joined state with an ownership `_ensures` as
  above.

**Tail-position ifs** — the last statement of a function, or one where both
arms `return` — are checked arm by arm against the function's own `ensures`, so
no join is computed at all.

## 7. Manipulating existentials (early returns + disjunctive posts)

`exists*` postconditions are auto-introduced by Pulse's matcher creating uvars
and solving them. This breaks down in a few common situations, addressed below. Worked examples of ghost statements and existential manipulation live in the PAL tests `test/return_ghost` and `test/ghost_arg`.

### 7.1 Disjunctive post with `if-then-else` and early `return`

If a function's post is
`exists* val_post. (if is_null ret then sl_failure else sl_success) ** ...`
and the body has `return NULL` inside a nested branch, Pulse tries to
discharge the post with the condition `is_null null`. The matcher cannot reduce
`if is_null null then A else B` to `A` while the witness for `val_post` is still
a uvar, even though the condition is definitionally `true`.

**Fix.** Before the early `return`, **explicitly introduce the existential with
the failure witnesses**:

```c
_ghost_stmt(introduce exists* (val_post: Helpers_X.obj_spec).
              (if is_null null
               then Helpers_X.obj_inv $(obj) 1.0R val_post
                 ** pure (val_post == reveal val_obj)
               else <success>)
            with (reveal val_obj));
return NULL;
```

Once witnesses are explicit, the `if` reduces and the matcher only has to match
`obj_inv … (reveal val_obj)` against the context. For the **consumer** side, eliminate such a disjunctive post in the *caller* via per-arm ghost helpers. Where the contract is simply "ownership unless null", prefer `_nullable` on the result, which emits `unless_null ret (…)` and comes with the elimination steps.

### 7.2 Eliminating an existential to give it a name (`with x. assert ...`)

When the context contains `exists* x. p x` and the next operation must refer to
`x` by name (pass it to a ghost helper, satisfy a pure equation):

```pulse
with w. assert (p w);   // binds w : erased _, brings p (reveal w) into context
```

This is the eliminator for `exists*`. Common uses: after unfolding a slprop with
an existential, name its witness before calling a helper; after a function call
whose post is `exists* val_post. ...`, name `val_post` to pin it. **Gotcha:**
`with x. _` (anonymous body) requires *exactly one* `exists*` in the
goal; if multiple, name each.

### 7.3 Introducing an existential with explicit witnesses

When the post has an `exists*` whose witnesses Pulse can't infer (opaque slprops,
`match`/`if` discriminants on uninferrable values, syntactic context mismatch),
provide them explicitly:

```pulse
introduce exists* x1 ... xn. p with w1 ... wn;
```

This *replaces* the matcher's uvar guess with the supplied terms; the matcher
then only discharges `p[w1/x1, ...]`.

### 7.4 Pattern combinator: name-then-introduce

`with v. assert q v; introduce exists* x. p x with v;` re-packages a context-form
existential into a goal-form existential when the two shapes differ but the
witness mapping is the identity (or a simple expression in `v`). Useful when the
context has `exists* v. q v` (e.g. from a call's post) and the goal needs
`exists* x. p x` (the enclosing function's post).

### 7.5 When to reach for explicit existentials

Default: let the matcher auto-introduce. Reach for explicit
`introduce exists* ... with ...` when you see:

- **Error 228 "Cannot prove `match cond with | true -> X | _ -> Y`"** where
  `cond` is definitionally `true`/`false` but Pulse can't normalize it under a
  uvar.
- **Error 339 "Cannot find witness"** for a post-condition existential.
- **Error 228 with a `(*?u…*)_` uvar** in the unprovable goal — Pulse failed to
  pick a witness.

Reach for `with v. assert ...` when a helper call needs to refer by name to a
witness the previous step existentialised, or when an `_ghost_stmt(unfold X)`
opened an `exists*` and the next step needs the witness.
