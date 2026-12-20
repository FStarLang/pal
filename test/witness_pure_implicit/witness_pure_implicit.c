#include "pal.h"
#include <stdint.h>

/* Issue #633: a `$witness` supplies the contract implicits that only `pure`
   clauses mention, for a callee without `_ghost_arg`s. */
void below(uint32_t *p)
  _requires((bool)_inline_pulse(UInt32.v $(*p) < $`bound /\ $`bound <= 100))
  _ensures(*p == _old(*p));

void call_below(void)
{
  uint32_t x = 7;
  _ghost_stmt($witness (hide 10));
  below(&x);
}

/* Expected to fail: the supplied value must satisfy the precondition. */
void call_below_bad(void)
{
  uint32_t x = 7;
  _ghost_stmt($witness (hide 200));
  below(&x);
}

/* The witness is sorted by name (`amin`, `zmax`); `m` is determined by the
   ownership of `*q`, and Pulse binds it between the two. */
void window(uint32_t *p, _plain uint32_t *q)
  _requires(_inline_pulse(uint32_t_pts_to $(q) 1.0R $`m ** pure(UInt32.v $`m < $`zmax)))
  _requires((bool)_inline_pulse(UInt32.v $(*p) <= $`zmax /\ $`amin <= UInt32.v $(*p)))
  _requires((bool)_inline_pulse($`zmax - $`amin == 4))
  _ensures(_inline_pulse(uint32_t_pts_to $(q) 1.0R $`m))
  _ensures(*p == _old(*p));

void call_window(void)
{
  uint32_t x = 7;
  uint32_t y = 2;
  _ghost_stmt($witness (hide (5, 9)));
  window(&x, &y);
}

/* A callee with `_ghost_arg`s takes only those, as before: `k` is solved
   from the equality. */
_ghost_arg(_specint w)
uint32_t gw(uint32_t a)
  _requires((bool)_inline_pulse($`k == hide (UInt32.v $(a))))
  _requires(a <= w)
  _ensures(return == a);

void call_gw(void)
{
  _ghost_stmt($witness (hide 10));
  gw(7);
}

/* In `fk(gw(x))` the witness is still `gw`'s. */
void fk(uint32_t v)
  _requires((bool)_inline_pulse($`k == hide (UInt32.v $(v))));

void call_nested(void)
{
  uint32_t x = 7;
  _ghost_stmt($witness (hide 10));
  fk(gw(x));
}

/* A comma in a string or char literal is not a component. */
_type(str_t, string)
_type(ch_t, FStar.Char.char)
_ghost_arg(str_t s) _ghost_arg(ch_t c) _ghost_arg(_specint n)
void named(uint32_t *p)
  _requires((bool)_inline_pulse(String.length $(s) == 3 /\ $(c) == ',' /\ UInt32.v $(*p) < $(n)))
  _ensures(*p == _old(*p));

void call_named(void)
{
  uint32_t x = 7;
  _ghost_stmt($witness (hide ("a,b", ',', 10)));
  named(&x);
}
