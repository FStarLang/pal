/* A function with neither a body nor a contract holds every global the file
 * writes, but not what a pointer stored in one points at: the caller's own
 * memory, whose address it put there (#608). So a call to one is refused when
 * a global may hold a pointer to memory it may write. A call through a function
 * pointer whose specification holds globals is refused too. */

#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

int32_t *gp;
void touch(void);                 /* e.g. { *gp = 0; } */

int32_t local(void)
    _requires(_live(gp))
    _ensures(_live(gp))
{
    int32_t x = 1;
    gp = &x;
    touch();
    gp = 0;
    return x;
}

int32_t heap(void)
    _requires(_live(gp))
    _ensures(_live(gp))
{
    int32_t *q = malloc(sizeof(int32_t));
    if (q == 0)
        return 1;
    *q = 1;
    gp = q;
    touch();
    gp = 0;
    int32_t r = *q;
    free(q);
    return r;
}

/* A call through a function pointer whose specification is that of a
   function holding globals, as `touch` does, cannot pass them. */
void through_pointer(void (*f)(void) _refine((_slprop) _inline_pulse(
                         is_valid $(this) true (pre_of Funcptr_touch.func_touch__fp)
                             (post_of Funcptr_touch.func_touch__fp))))
{
    f();
}

void pass_touch(void)
{
    through_pointer(touch);
}
