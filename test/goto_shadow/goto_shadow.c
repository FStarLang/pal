#include "pal.h"
#include <stdint.h>
/* An arm-local `x` that no `goto` leaves from does not stop the code after
 * the label from naming the global. */
static const int32_t x = 0;
int32_t q(int32_t a) _ensures(return == 0) {
    if (a == 0) { int32_t y = 5; y = y + 1; goto out; }
    if (a == 1) { int32_t x = 5; x = x + 1; }
out:
    return x;
}
