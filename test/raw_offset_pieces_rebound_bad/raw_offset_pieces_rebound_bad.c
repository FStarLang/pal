#include "pal.h"
#include <stdint.h>

struct queue { uint16_t count; uint16_t limit; };

/* After `q = r`, `q->count` is `r`'s count, not a piece of the object the
   contract hands in at the caller's `q`: the contract's raw address for that
   piece must not be used, or this would verify returning `q`'s old count. */
uint16_t rebound(_plain struct queue *q, _plain struct queue *r)
    _requires(_inline_pulse(uint16_t_pts_to $(q) 1.0R $`c ** uint16_t_pts_to ($(q) +! 2sz) 1.0R $`l))
    _requires(_inline_pulse(uint16_t_pts_to $(r) 1.0R $`c2 ** uint16_t_pts_to ($(r) +! 2sz) 1.0R $`l2))
    _ensures(_inline_pulse(uint16_t_pts_to $(q) 1.0R $`c ** uint16_t_pts_to ($(q) +! 2sz) 1.0R $`l))
    _ensures(_inline_pulse(uint16_t_pts_to $(r) 1.0R $`c2 ** uint16_t_pts_to ($(r) +! 2sz) 1.0R $`l2 **
                           pure ($(return) == $`c)))
{
    q = r;
    return q->count;
}
