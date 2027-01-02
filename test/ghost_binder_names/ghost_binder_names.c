#include "pal.h"
#include <stddef.h>
#include <stdint.h>

// Inline Pulse binds names of its own next to the names PAL generates, and
// spells a generated name out to mean the C object (`var_n`, `loc_i`). None
// of these binders is a name PAL generates: `variable` and `vars` (no
// `var_`), `local`, `tmp_i` and `tmpi` (no digits), `ret`, `v` and `x`; nor
// is a constructor, qualified or not, or a literal in a pattern.

int32_t binders(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  int32_t i = n;
  _ghost_stmt(let variable : Int32.t = var_n);
  _ghost_stmt(let (vars, local) = (var_n, 1l));
  _ghost_stmt(with v. assert (int32_t_pts_to loc_i 1.0R v));
  _ghost_stmt(assert (pure (Int32.v variable == Int32.v $(n) /\ vars == var_n)));
  _ghost_stmt(assert (pure ((fun (tmp_i: Int32.t) -> Int32.v tmp_i < 10) $(i))));
  _ghost_stmt(assert (pure (forall (tmpi: Int32.t). Int32.v tmpi == Int32.v $(n) ==> Int32.v tmpi < 10)));
  _ghost_stmt(assert (pure (match Some $(n) with | Some ret -> Int32.v ret < 10 | None -> False)));
  _ghost_stmt(assert (pure (let ret = $(n) in Int32.v ret < 10)));
  _ghost_stmt(let h : (x: Int32.t { Int32.v x < 10 /\ x == $(n) }) = var_n);
  _ghost_stmt(let ok : squash (Int32.v var_n < 10) = ());
  _ghost_stmt(let FStar.Pervasives.Native.Mktuple2 k2 m2 = (0l, var_n));
  _ghost_stmt(assert (pure (forall (k:nat).let m = $(n) in Int32.v m < 10)));
  _ghost_stmt(assert (pure (match Some $(n) with | FStar.Pervasives.Native.Some m -> Int32.v m < 10 | _ -> False)));
  _ghost_stmt(assert (pure (match ($(n), -1) with | m, -1 -> Int32.v m < 10 | _ -> False)));
  int32_t j = (_ghost_stmt(let w : Int32.t = var_n), i);
  _assert(_inline_pulse(pure (exists (k: Int32.t). k == $(j) /\ Int32.v k < 10)));
  return j;
}

// `v` next to `SizeT.v` in what `$(a[i])` translates to.
int32_t element(_array int32_t *a, size_t i)
  _requires(a._length == 4 && i < 4 && (_Bool)_inline_pulse(let v = 7l in $(a[i]) == v))
  _ensures(_inline_pulse(pure (let v = 7l in $(return) == v)))
{
  _ghost_stmt(assert (pure (let v = 7l in $(a[i]) == v)));
  return a[i];
}

union num { int32_t i; uint32_t u; };

// `v` next to `Union_num_i?.v` in what `$(x->i)` translates to.
int32_t member(const union num *x)
  _requires(x->i._active && (_Bool)_inline_pulse(let v = 10l in Int32.v $(x->i) < Int32.v v))
  _ensures(return < 10)
{
  return x->i;
}

struct pair { int32_t a; int32_t b; };

// A record pattern's label is a generated name, and not a binder.
int32_t label(struct pair s)
  _requires(s.a < 10)
  _ensures(return == s.a)
{
  _ghost_stmt(assert (pure (let { fld_a = first } = $(s) in Int32.v first < 10)));
  return s.a;
}

int32_t id(int32_t x) _ensures(return == x) { return x; }

// A `pal_at_call` hint's `$arg(0)` is the read of `i`, which no binder names.
int32_t at_call(int32_t n)
  _requires(n >= 0 && n < 10)
  _ensures(return == n)
{
  int32_t i = n;
  _ghost_stmt(pal_at_call assert (pure (let v = 10l in Int32.v $arg(0) < Int32.v v)));
  return id(i);
}

// A `_pure` function's `return` is `ret`; a binder of another name around it
// is fine.
_pure int32_t ident(int32_t a)
  _requires(a < 100)
  _ensures(_inline_pulse((fun (r: Int32.t) -> Int32.v $(return) < 100) 0l))
{
  return a;
}

// A contract binds, and names the parameter both ways.
int32_t contract(int32_t n)
  _requires(_inline_pulse(pure (let m = var_n in Int32.v m >= 0 /\ Int32.v $(n) < 10)))
  _ensures(_inline_pulse(pure (forall (m: Int32.t). m == $(return) ==> Int32.v m < 10)))
{
  return n;
}
