#include "pal.h"
#include <stdint.h>

/* The `break` exits only the `while (1)` loop, so `r = 7` runs: claiming
 * the case is never left must fail. */
int32_t skipped(int32_t s)
    _ensures(s == 0 ==> return == 0)
{
    int32_t r = 0;
    switch (s) {
    case 0: {
        while (1)
            _invariant(r == 0)
        {
            break;
        }
        r = 7;
        break;
    }
    default:
        break;
    }
    return r;
}
