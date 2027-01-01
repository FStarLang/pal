/* A body `--only-function` leaves out is checked in a run of its own. With no
 * contract, its callers here hold every global for it, since it may write any,
 * as a function with no body and no contract may (#608). The `_bad` functions
 * must fail (expected-verification-failures.txt). */

#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

int32_t g;

void touch(void);                  /* e.g. { g = 0; } */

void mid(void)
{
    touch();
}

void zero(void)
{
    g = 0;
}

void quiet(void)
    _ensures(true)
{
}

int32_t mid_bad(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    mid();
    return g;
}

int32_t zero_bad(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    zero();
    return g;
}

/* A contract says what is written, whether or not the body is here. */
int32_t quiet_kept(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    quiet();
    return g;
}
