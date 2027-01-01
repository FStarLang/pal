#include "pal.h"
#include "scratch.h"

/* The declaration comes from a header's macro, the case values from its
   enumeration. */
int32_t tile_sides(tile_t t)
{
    int32_t r = 0;
    switch (t)
        _ensures(_live(r) && r == 4)
    {
        SCRATCH(n);
    case TILE_DOT: n = 4; r = n; break;
    case TILE_LINE: n = 2; r = n + n; break;
    case (tile_t)TILE_BOX: n = 1; r = 4 * n; break;
    default: n = 4; r = n; break;
    }
    return r;
}

/* Must fail: a line has two sides here. */
int32_t tile_sides_bad(tile_t t)
    _ensures(return == 4)
{
    int32_t r = 0;
    switch (t)
        _ensures(_live(r) && (t == TILE_LINE ==> r == 4))
    {
        SCRATCH(n);
    case TILE_DOT: n = 4; r = n; break;
    case TILE_LINE: n = 2; r = n; break;
    default: n = 4; r = n; break;
    }
    return r;
}
