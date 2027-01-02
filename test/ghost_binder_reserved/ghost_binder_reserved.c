#include "pal.h"
#include <stddef.h>
#include <stdint.h>

// Inline Pulse may spell out a name PAL generates (`var_n` for the parameter
// `n`, `loc_i` for the storage of the local `i`) to mean the C object, but it
// may not bind such a name: everything in the binder's scope -- PAL's code
// after a ghost step, the translation of an antiquotation -- would then mean
// the binder. Nor may an `_include_pulse` define one (at the end). Each
// function below makes a false claim, which verified while PAL let the binder
// or the definition through.

// A statement's `let` makes the loop read 100 for `n`.
int32_t stmt_let(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return >= 100)
{
  int32_t i = 0;
  _ghost_stmt(let var_n : Int32.t = 100l);
  while (i < n)
    _invariant(_live(i) && 0 <= i && i <= 100)
  {
    i = i + 1;
  }
  return i;
}

// The same, in an expression.
int32_t expr_let(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return >= 100)
{
  int32_t i = (_ghost_stmt(let var_n : Int32.t = 100l), n);
  return i;
}

// A `with` names the value of `i` as `n`.
int32_t with_binder(int32_t n)
  _requires(n == 5)
  _ensures(return == 0)
{
  int32_t i = 0;
  _ghost_stmt(with var_n. assert (int32_t_pts_to $&(i) 1.0R var_n));
  return n;
}

// A pattern of a `let`.
int32_t let_pattern(int32_t n)
  _requires(n == 5)
  _ensures(return == 100)
{
  _ghost_stmt(let (k, var_n) = (0l, 100l));
  return n;
}

// A pattern with a qualified constructor.
int32_t qual_let_stmt(int32_t n)
  _requires(n == 5)
  _ensures(return == 100)
{
  _ghost_stmt(let FStar.Pervasives.Native.Mktuple2 k var_n = (0l, 100l));
  return n;
}

int32_t five(void) _ensures(return == 5) { return 5; }

// The function a call calls.
int32_t callee_name(void)
  _ensures(return == 100)
{
  _ghost_stmt(let func_five = (fun (_: unit) -> 100l));
  return five();
}

// The same, as a Pulse `fn`.
int32_t local_fn(void)
  _ensures(return == 100)
{
  _ghost_stmt(fn func_five (_: unit) returns r : Int32.t ensures pure (r == 100l) { 100l });
  return five();
}

// The read of the storage of `i`.
int32_t storage_op(int32_t n)
  _requires(n == 5)
  _ensures(return == 100)
{
  int32_t i = n;
  _ghost_stmt(let int32_t_read = (fun (p: ptr) -> 100l));
  return i;
}

int32_t first(int32_t a, int32_t b) _ensures(return == a) { return a; }

// The temporary holding `i`, read earlier in the same expression.
int32_t temporary(int32_t n)
  _requires(n == 5)
  _ensures(return == 100)
{
  int32_t i = n;
  return first(i, (_ghost_stmt(let tmp2_i : Int32.t = 100l), 0));
}

// `fun`: `$(n)` inside it means the binder.
int32_t fun_binder(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure ((fun var_n -> Int32.v $(n) >= 100) 100l)));
  return n;
}

// `fun` spelt `λ`, which the scan does not read: every name may be a binder.
int32_t unclear(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure ((λ var_n -> Int32.v $(n) >= 100) 100l)));
  return n;
}

// `forall`.
int32_t forall_binder(int32_t n)
  _requires(n >= 0 && n < 5)
  _ensures(return == n)
{
  _assert(_inline_pulse(pure (forall var_n. Int32.v var_n == 5 ==> Int32.v $(n) == 5)));
  return n;
}

// `exists`.
int32_t exists_binder(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _assert(_inline_pulse(pure (exists var_n. var_n == 100l /\ Int32.v $(n) >= 100)));
  return n;
}

// `forall` right after `).`.
int32_t dot_forall(int32_t n)
  _requires(n >= 0 && n < 5)
  _ensures(return == n)
{
  _assert(_inline_pulse(pure (exists (k:nat).forall var_n. Int32.v var_n == 5 ==> Int32.v $(n) == 5)));
  return n;
}

// A `match` case.
int32_t match_binder(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure (match Some 100l with | Some var_n -> Int32.v $(n) >= 100 | None -> False)));
  return n;
}

// A `match` case with a qualified constructor.
int32_t qual_case(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure (match Some 100l with | FStar.Pervasives.Native.Some var_n -> Int32.v $(n) >= 100 | _ -> False)));
  return n;
}

// A `match` case with a negative literal.
int32_t neg_case(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure (match (100l, -1) with | var_n, -1 -> Int32.v $(n) >= 100 | _ -> False)));
  return n;
}

// The binder of `match ... as ... returns`, in scope in the type it returns.
int32_t match_as(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure ((match 100l as var_n returns (u: unit { Int32.v $(n) >= 100 }) with | _ -> ()) == ())));
  return n;
}

// `let ... in`.
int32_t let_in(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure (let var_n = 100l in Int32.v $(n) >= 100)));
  return n;
}

_pure int32_t half(int32_t x) _requires(x >= 0) _ensures(return >= 0) { return x / 2; }

// The second function of a `let rec`, which hides the `_pure` function.
int32_t rec_and(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure (let rec f (k: nat) : nat = k and func_half (x: Int32.t) : Int32.t = 100l in Int32.v $(half(n)) >= 100)));
  return n;
}

// A refinement's binder.
int32_t refinement_binder(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  _ghost_stmt(let h : (var_n: Int32.t { Int32.v $(n) >= 100 }) = 100l);
  return n;
}

struct pair { int32_t a; int32_t b; };

// A record pattern.
int32_t record_pattern(int32_t n, struct pair s)
  _requires(n >= 0 && n < 10 && s.a == 100)
  _ensures(return == n)
{
  _ghost_stmt(assert (pure (let { fld_a = var_n } = $(s) in Int32.v $(n) >= 100)));
  return n;
}

// A contract.
int32_t contract_let(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(_inline_pulse(pure (let var_n = 100l in Int32.v $(n) >= 100)))
{
  return n;
}

// `let` right after `).`, in a contract.
int32_t ens_dot_let(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(_inline_pulse(pure (forall (k:nat).let var_n = 100l in Int32.v $(n) >= 100)))
{
  return n;
}

// A binder of a name PAL does not reserve, around an antiquotation whose
// translation names it: `$(p == NULL)` is `var_p `ptr_eq` null`.
void null_capture(_nullable int32_t *p)
  _requires(p != NULL)
{
  _ghost_stmt(assert (pure (let null : ptr = $(p) in $(p == NULL))));
}

// The same in a contract: `$type(_specint)` is `int`, which makes `k` a `nat`.
void contract_type_capture(void)
  _ensures(_inline_pulse(pure (let int = nat in forall (k: $type(_specint)). k >= 0)))
{
}

void take(_nullable int32_t *p) { }

// The same around a `pal_at_call` hint's `$arg(0)`, which is `null` here.
void at_call_null(_nullable int32_t *q)
  _requires(q != NULL)
{
  _ghost_stmt(pal_at_call assert (pure (let null = var_q in is_null $arg(0) == false)));
  take(NULL);
}

// A top-level definition of an `_include_pulse` is what a function that
// names it opens: here the pure global `limit`, the read of an `int32_t`, a
// `_let`, and (spelt with a `let open`) the pure global `bound`.
const int32_t limit = 5;

_include_pulse(Limit_capture, let var_limit : Int32.t = 100l)

int32_t global_capture(void)
  _ensures(return == 100)
{
  return limit;
}

_include_pulse(Read_capture, let int32_t_read (p: Pulse.Lib.C.Palow.Ptr.ptr) : Int32.t = 100l)

int32_t read_capture(int32_t n)
  _requires(n == 5)
  _ensures(return == 100)
{
  int32_t i = n;
  return i;
}

_let(int32_t seven(int32_t x), 7)

_include_pulse(Seven_capture, let func_seven (x: Int32.t) : Int32.t = 100l)

int32_t let_capture(void)
  _ensures(return == seven(0))
{
  return 100;
}

const int32_t bound = 5;

_include_pulse(Bound_capture,
let var_bound : Int32.t =
  let open FStar.Int32 in 100l
)

int32_t open_capture(void)
  _ensures(return == 100)
{
  return bound;
}

// An include named like the module of the pure global `cap` is merged into
// it, so its `not` is what a function that reads `cap` opens.
const int32_t cap = 5;

_include_pulse(Global_cap, let not (b: bool) : bool = b)

int32_t merged(int32_t c)
  _requires(c == 5)
  _ensures(return == 1)
{
  if (c != cap) return 1;
  return 0;
}

// The same for a `_type` whose body adds a top-level definition, and for
// every name of a top-level pattern (the include sorts after `Global_level`).
const int32_t level = 5;

_type(level_evil, int
let var_level : Int32.t = 100l)

int32_t type_capture(void)
  _ensures(return == 100)
{
  return level;
}

const int32_t depth = 5;

_include_pulse(Zz_tuple,
let x_unused, var_depth = (0l, 100l)
let zz_one : Int32.t = 1l
)

int32_t tuple_capture(void)
  _ensures(return == 100)
{
  _ghost_stmt(assert (pure (zz_one == 1l)));
  return depth;
}

// The methods of a `class` are top-level names too.
const int32_t mark = 5;

_include_pulse(Zz_class,
class has_mark = { var_mark : Int32.t }
instance the_mark : has_mark = { var_mark = 100l }
let zz_two : Int32.t = 2l
)

int32_t class_capture(void)
  _ensures(return == 100)
{
  _ghost_stmt(assert (pure (zz_two == 2l)));
  return mark;
}

_include_pulse(Zz_instance, class has_k = { kk : Int32.t } instance inv_k : has_k = { kk = 1l })

// A function pointer's wrapper, and a name a generated module defines
// without a reserved prefix: here the type `ty_small` of `Type_small`.
int32_t add1(int32_t x)
  _requires(x < 100)
  _ensures(return == x + 1)
{
  return x + 1;
}

typedef int32_t (*unary)(int32_t);

_include_pulse(Fp_capture, let func_add1__fp (x: Int32.t) : Int32.t = 100l)

_include_pulse(Fp_other, let func_other__fp (x: Int32.t) : Int32.t = x)

int32_t call_add1(void)
{
  unary f = add1;
  return f(7);
}

_type(small, x:int{x < 10})

_include_pulse(Zz_small, let ty_small : Type = x:int{x > 1000})

void small_capture(void)
  _ensures(_inline_pulse(pure (forall (y: ty_small). y > 1000)))
{
}

// What the owner map takes an include to define counts too: a local `let`
// on a line of its own.
_include_pulse(Zz_local,
let zz_three : Int32.t =
let var_k = 3l
in var_k
)

// A `%splice` defines whatever its tactic builds: here, from a string, which
// no scan reads, the library's `sizet_of_uint64` (prefix `sizet_`), which the
// library opens before every module. A `_type` body may not have one either.
_include_pulse(Zz_splice,
let mk_decl (nm: string) : FStar.Tactics.V2.Tac FStar.Tactics.V2.decls =
  let open FStar.Tactics.V2 in
  let fv = pack_fv (FStar.List.Tot.append (cur_module ()) [nm]) in
  let lb = { lb_fv = fv; lb_us = []; lb_typ = quote (FStar.UInt64.t -> FStar.SizeT.t); lb_def = quote (fun (_: FStar.UInt64.t) -> 100sz) } in
  [pack_sigelt (Sg_Let { isrec = false; lbs = [lb] })]

%splice[] (mk_decl "sizet_of_uint64")

let zz_four : Int32.t = 4l
)

size_t splice_capture(uint64_t n)
  _ensures(return == 100)
{
  _ghost_stmt(assert (pure (zz_four == 4l)));
  return (size_t) n;
}

_type(spliced, int
%splice_t[hidden] (fun () -> (true, [], None)))
