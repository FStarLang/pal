/* What a `void *` stored in a global points at may be the caller's own
 * memory, which a function with neither a body nor a contract may write
 * (#608). So a call to one is refused, as for any other pointer global. */

#include "pal.h"
#include <stdint.h>

void *gv;
void touch(void);                 /* e.g. { *(int32_t *)gv = 0; } */

int32_t untyped(void)
    _requires(_live(gv))
    _ensures(_live(gv))
{
    int32_t x = 1;
    gv = &x;
    touch();
    gv = 0;
    return x;
}
