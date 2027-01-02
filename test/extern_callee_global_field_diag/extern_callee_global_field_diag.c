/* What a pointer field of an element of a global array of structs points at
 * may be the caller's own memory, which a function with neither a body nor a
 * contract may write (#608). So a call to one is refused. */

#include "pal.h"
#include <stdint.h>

struct GS { int32_t n; int32_t *p; };
struct GS gs[2];
void touch(void);                 /* e.g. { *gs[1].p = 0; } */

int32_t field(void)
    _requires(_live(gs))
    _ensures(_live(gs))
{
    int32_t x = 1;
    gs[1].p = &x;
    touch();
    gs[1].p = 0;
    return x;
}
