#include "pal.h"
#include <stdint.h>

/* A `pal_at_call` hint runs its ghost statement after the call's arguments
 * are evaluated and before the call. Here the ghost takes away the points-to
 * the argument `*p` reads, so before the statement it would be too early. */

void use(_plain int32_t *q, int32_t v)
  _preserves(_inline_pulse(AtCall.owes $(q) $(v)));

int32_t get(_plain int32_t *q, int32_t v)
  _preserves(_inline_pulse(AtCall.owes $(q) $(v)))
  _ensures(return == v);

int32_t id(int32_t v)
  _ensures(return == v);

/* An expression statement. `$arg(1)` is the value `*p` read. */
void stmt(_plain int32_t *p)
  _preserves(_inline_pulse(AtCall.plain_pts_to $(p) 7l))
{
  _ghost_stmt(pal_at_call AtCall.lend $arg(0) $arg(1));
  use(p, *p);
  _ghost_stmt(AtCall.settle $(p) 7l);
}

/* A declaration with an initializer, and an assignment. */
int32_t bind(_plain int32_t *p)
  _preserves(_inline_pulse(AtCall.plain_pts_to $(p) 7l))
  _ensures(return == 14)
{
  _ghost_stmt(pal_at_call AtCall.lend $arg(0) $arg(1));
  int32_t r = get(p, *p);
  _ghost_stmt(AtCall.settle $(p) 7l);
  int32_t s;
  _ghost_stmt(pal_at_call AtCall.lend $arg(0) $arg(1));
  s = get(p, *p);
  _ghost_stmt(AtCall.settle $(p) 7l);
  return r + s;
}

/* A `return`: the ghost after the call has nowhere to go, so the contract
 * keeps `owes`. */
int32_t ret(_plain int32_t *p)
  _requires(_inline_pulse(AtCall.plain_pts_to $(p) 7l))
  _ensures(_inline_pulse(AtCall.owes $(p) 7l))
  _ensures(return == 7)
{
  _ghost_stmt(pal_at_call AtCall.lend $arg(0) $arg(1));
  return get(p, *p);
}

/* An argument that is itself a call: the hint belongs to the outermost one,
 * and `$arg(1)` is the value the inner call returned. */
void nested(_plain int32_t *p)
  _preserves(_inline_pulse(AtCall.plain_pts_to $(p) 8l))
{
  _ghost_stmt(pal_at_call AtCall.lend_at $arg(0) 8l $arg(1));
  use(p, id(*p));
  _ghost_stmt(AtCall.settle_at $(p) _ 8l);
}

/* A `$witness` for the same call may stand between the hint and the call. */
_ghost_arg(int32_t k)
void use_k(_plain int32_t *q)
  _preserves(_inline_pulse(AtCall.owes $(q) $(k)));

void witnessed(_plain int32_t *p)
  _preserves(_inline_pulse(AtCall.plain_pts_to $(p) 7l))
{
  _ghost_stmt(pal_at_call AtCall.lend $arg(0) 7l);
  _ghost_stmt($witness (hide 7l));
  use_k(p);
  _ghost_stmt(AtCall.settle $(p) 7l);
}
