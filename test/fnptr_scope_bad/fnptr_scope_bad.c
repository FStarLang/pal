#include <stdint.h>
#include "pal.h"

int32_t id(int32_t x) _ensures(return == x) { return x; }
int32_t small(int32_t x) _requires(x < 5) { return x; }

void wrong_result(void)
{
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) {
        int32_t (*g)(int32_t) = id;
        int32_t r = g(1);
        _assert(r == 2);
    }
}

void broken_requires(void)
{
    for (int32_t i = 0; i < 7; i++) _invariant(0 <= i && i <= 7) {
        int32_t (*g)(int32_t) = small;
        g(i);
    }
}
