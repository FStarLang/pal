/* GNU `__extension__` has no semantics: it only silences -pedantic
 * warnings, so whatever it wraps translates as if it were not there. */

#include "pal.h"
#include <stdint.h>

char const *control(void) { return __PRETTY_FUNCTION__; }

char const *pretty(void) { return __extension__ __PRETTY_FUNCTION__; }

char const *func(void) { return __extension__ __func__; }

int64_t widen(int32_t x)
    _requires(x < 100 && x > -100)
    _ensures(return == x + 1)
{
    return __extension__ (int64_t)x + 1LL;
}

uint32_t through_lvalue(uint32_t *p)
    _ensures(*p == 5)
    _ensures(return == 5)
{
    (__extension__ *p) = 5;
    return __extension__ *p;
}
