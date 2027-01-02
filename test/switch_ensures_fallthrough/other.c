#include "pal.h"
#include "shapes.h"

/* Case values from a header: enum constants, a macro and a cast. */
int32_t corners(shape_t s, int32_t a)
{
    int32_t r = 1;
    switch (s)
        _ensures(_live(r) && r >= 0)
    {
    case SHAPE_BOX: r = -4;
    case SHAPE_LINE: r = r + 6;
    case (shape_t)SHAPE_NONE: r = r + a; break;
    case SHAPE_DOT: r = 1; break;
    default: r = 0; break;
    }
    return r;
}

/* Must fail: `SHAPE_BOX` falls through into the cases after it. */
int32_t corners_bad(shape_t s)
{
    int32_t r = -1;
    switch (s)
        _ensures(_live(r) && (s == SHAPE_BOX ==> r == -4))
    {
    case SHAPE_BOX: r = -4;
    case SHAPE_LINE: r = r + 6;
    case (shape_t)SHAPE_NONE: r = r + 1; break;
    default: r = 0; break;
    }
    return r;
}
