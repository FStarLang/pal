#include "pal.h"
#include <stdint.h>
/* The code after a label names the global, whether or not a `goto` leaves the
 * scope of a local with the same name. */
static const int32_t x = 0;
int32_t q(int32_t a) _ensures(return == 0) {
    if (a == 0) { int32_t y = 5; y = y + 1; goto out; }
    if (a == 1) { int32_t x = 5; x = x + 1; }
out:
    return x;
}

int32_t with_ensures(int32_t a)
    _ensures(return == 0)
{
    if (a == 0) _ensures(a != 0) {
        int32_t x = 5;
        goto out;
    }
    return 0;
out:
    return x;
}

int32_t plain(int32_t a)
    _ensures(return == 0)
{
    if (a == 0) {
        int32_t x = 5;
        x = x + 1;
        goto out;
    }
out:
    return x;
}
