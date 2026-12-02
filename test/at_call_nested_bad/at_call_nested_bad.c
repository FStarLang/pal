#include "pal.h"
#include <stdint.h>

/* The hint runs after *all* the arguments, the calls among them included: an
 * argument that needs what the ghost produces is evaluated without it. */

void use(_plain int32_t *q, int32_t v)
  _preserves(_inline_pulse(AtCall.owes $(q) $(v)));

int32_t peek(_plain int32_t *q)
  _preserves(_inline_pulse(AtCall.owes $(q) 7l))
  _ensures(return == 7);

void nested(_plain int32_t *p)
  _preserves(_inline_pulse(AtCall.plain_pts_to $(p) 7l))
{
  _ghost_stmt(pal_at_call AtCall.lend $arg(0) 7l);
  use(p, peek(p));
  _ghost_stmt(AtCall.settle $(p) 7l);
}
