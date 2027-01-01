#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* `*q` lent out for a call and settled once it returns. */
_include_pulse(H,
  let owes (q: ptr) : slprop = exists* (v: Int32.t). int32_t_pts_to q 1.0R v
  ghost fn lend (q: ptr)
    requires exists* (v: Int32.t). int32_t_pts_to q 1.0R v
    ensures owes q
  { fold (owes q) }
  ghost fn settle (q: ptr)
    requires owes q
    ensures exists* (v: Int32.t). int32_t_pts_to q 1.0R v
  { unfold (owes q) }
)

/* needs `*q` in its lent form, and leaves it so */
bool check(_plain int32_t *q)
  _preserves(_inline_pulse(H.owes $(q)));

#define CHECK_LENT(q) \
  (_ghost_stmt(H.lend $(q)), _ghost_stmt(pal_after H.settle $(q)), check(q))
