#include <stdlib.h>
#include <stdint.h>
#include "pal.h"

/* `*b` and `*(b + i)` on an array are the subscripts they are in C. */

struct pt { int32_t x; int32_t y; };

void set(int32_t *p) _ensures(*p == 7) { *p = 7; }

void heap(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    *b = 3;
    *(b + 1) = 4;
    *b += 2;
    int32_t v = *b;
    _assert(v == 5 && b[1] == 4);
    set(&*b);
    v = b[0];
    _assert(v == 7);
    free(b);
}

void heap_struct(void)
{
    struct pt *b = calloc(4, sizeof(struct pt));
    if (!b) return;
    *b = (struct pt){ .x = 1, .y = 2 };
    (b + 2)->x = 5;
    (*(b + 2)).y = 6;
    struct pt v = b[2];
    _assert(v.x == 5 && v.y == 6);
    free(b);
}

void heap_loop(size_t n)
    _requires(1 <= n && n <= 100)
{
    int32_t *b = calloc(n, sizeof(int32_t));
    if (!b) return;
    for (size_t i = 0; i < n; i++)
        _invariant(i <= n && b._length == n)
        _invariant(_forall(size_t j, j < i ==> b[j] == 1))
    {
        *(b + i) = 1;
    }
    int32_t v = *b;
    _assert(v == 1);
    free(b);
}

void param(_array int32_t *b)
    _requires(b._length == 4 && b[1] == 1)
    _ensures(b[1] == 3)
{
    *(b + 1) += 2;
}

int32_t param_field(const _array struct pt *b, size_t i)
    _requires(b._length == 4 && i < 4)
    _ensures(return == b[i].y)
{
    return (b + i)->y;
}

/* An offset through a cast counts in elements of the cast's type. */
void cast_offset(size_t n)
    _requires(n < 8)
{
    int32_t *b = calloc(8, sizeof(int32_t));
    if (!b) return;
    *(int32_t *)((char *)b + 4) = 3;
    *(int32_t *)((int64_t *)b + 1) = 4;
    _assert(b[1] == 3 && b[2] == 4);
    set((int32_t *)((char *)b + n * sizeof(int32_t)));
    _assert(b[n] == 7);
    set((int32_t *)((uint32_t *)b + 1));
    _assert(b[1] == 7);
    free(b);
}

void cast_offset_field(void)
{
    struct pt *b = calloc(4, sizeof(struct pt));
    if (!b) return;
    ((struct pt *)((char *)b + sizeof(struct pt)))->y = 7;
    int32_t v = b[1].y;
    _assert(v == 7);
    free(b);
}

void cast_offset_param(_array int32_t *b)
    _requires(b._length == 4)
    _ensures(b[1] == 3)
{
    *(int32_t *)((char *)b + 4) = 3;
}
