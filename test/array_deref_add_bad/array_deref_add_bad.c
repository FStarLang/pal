#include <stdlib.h>
#include <stdint.h>
#include "pal.h"

struct pt { int32_t x; int32_t y; };

void wrong_value(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    *b = 3;
    int32_t v = *b;
    _assert(v == 4);
    free(b);
}

void unwritten(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    *b = 3;
    int32_t v = *(b + 1);
    free(b);
}

void heap_bound(void)
{
    int32_t *b = calloc(4, sizeof(int32_t));
    if (!b) return;
    *(b + 4) = 3;
    free(b);
}

void param_bound(_array struct pt *b)
    _requires(b._length == 4)
{
    (b + 4)->x = 3;
}
