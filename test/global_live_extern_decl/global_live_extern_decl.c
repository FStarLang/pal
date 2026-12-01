/* `_live(g)` in the contract of a function with no body is `g`'s points-to,
 * as in one with a body: the caller hands it over and gets it back, and
 * knows of `g`'s value what the contract says. */

#include "pal.h"
#include <stdint.h>

extern uint32_t counter;

/* Defined in another unit. */
void bump(void)
    _requires(_live(counter)) _requires(counter < 100)
    _ensures(_live(counter)) _ensures(counter == _old(counter) + 1);

void caller(void)
    _requires(_live(counter)) _requires(counter == 0)
    _ensures(_live(counter)) _ensures(counter == 2)
{
    bump();
    bump();
}
