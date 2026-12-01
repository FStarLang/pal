/* `_live(g)` in the contract of a function with no body is `g`'s points-to,
 * as in one with a body. The callee may write `g`; its caller must not keep
 * the value it had before the call. */

#include "pal.h"
#include <stdint.h>

extern uint32_t counter;

/* Defined in another unit. */
void bump(void)
    _requires(_live(counter))
    _ensures(_live(counter));

void caller(void)
    _requires(_live(counter)) _requires(counter == 0)
    _ensures(_live(counter)) _ensures(counter == 0)
{
    bump();
}
