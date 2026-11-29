#include "pal.h"
#include <stdint.h>

/* Without `pal_at_call` the ghost runs before the arguments are evaluated:
 * `lend` takes the points-to away, and the read of `*p` then has none. */

void use(_plain int32_t *q, int32_t v)
  _preserves(_inline_pulse(AtCall.owes $(q) $(v)));

void stmt(_plain int32_t *p)
  _preserves(_inline_pulse(AtCall.plain_pts_to $(p) 7l))
{
  _ghost_stmt(AtCall.lend $(p) 7l);
  use(p, *p);
  _ghost_stmt(AtCall.settle $(p) 7l);
}
