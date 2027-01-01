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

/* The fourth byte is in element 1, not the start of element 4. */
void set(int32_t *p) _ensures(*p == 7);

void cast_lent(void)
{
    int32_t *b = calloc(8, sizeof(int32_t));
    if (!b) return;
    set((int32_t *)((char *)b + 4));
    int32_t v = b[1];
    _assert(v == 0);
    free(b);
}

void cast_field_bound(void)
{
    struct big { int32_t z[20]; };
    struct pt *b = calloc(4, sizeof(struct pt));
    if (!b) return;
    ((struct pt *)((struct big *)b + 3))->y = 7;
    free(b);
}

void cast_store(_array int32_t *b)
    _requires(b._length == 8 && b[1] == 0)
    _ensures(b[1] == 0)
{
    *(int32_t *)((char *)b + 4) = 3;
}
