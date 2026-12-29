#include "pal.h"
#include <stdint.h>

/* The code after `out:` is translated at each `goto`, where the arm's own
 * `x` is still bound; the `x` there is another one. */
int32_t with_ensures(int32_t a)
    _ensures(return == 0)
{
    if (a == 0) _ensures(a != 0) {
        int32_t x = 5;
        goto out;
    }
    return 0;
out:;
    int32_t x = 0;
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
out:;
    int32_t x = 0;
    return x;
}
