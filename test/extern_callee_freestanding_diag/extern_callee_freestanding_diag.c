/* In a freestanding program, a function under a C library name is the
 * program's own (C11 4p6), even in a system header: it is checked as any
 * other function with neither a body nor a contract is (#608). */

#include <stdint.h>
#include <mylib.h>
#include "pal.h"

int32_t *gp;

int32_t own_printf(const char *fmt)
    _requires(_live(gp))
    _ensures(_live(gp))
{
    int32_t x = 1;
    gp = &x;
    printf(fmt);
    gp = 0;
    return x;
}
