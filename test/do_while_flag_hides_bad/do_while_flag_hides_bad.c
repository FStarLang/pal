#include "pal.h"
#include <stdint.h>

int32_t g;

/* The flag would stay declared after the loop and stand for the global. */
int32_t f(void)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && return == 1)
{
    int32_t s = 0;
    do _do_while_first(g) _invariant(_live(g) && _live(s))
    {
        s = 1;
    } while (s == 0);
    return g;
}

/* A renamed local is reported by its own name. */
int32_t uninitialised(void)
{
    int32_t g;
    return g;
}
