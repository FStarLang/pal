#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

// A cast that keeps the whole address compares the pointers themselves, so
// these callees are known to leave `*x` alone.

void same(int32_t **x)
    _ensures(*x == _old(*x))
{
}

void same_void(int32_t **x)
    _ensures((void *)*x == (const void *)_old(*x))
{
}

void same_address(int32_t **x)
    _ensures((uintptr_t)*x == _old((uintptr_t)*x))
{
}

void still_freed(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    same(&b);
    same_void(&b);
    same_address(&b);
    free(b);
}

void copies(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *c = (int32_t *)(uintptr_t)(void *)b;
    free(c);
}

void second_name(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    int32_t *q = (int32_t *)(void *)p;
    *q = 5;
    _assert(x == 5);
}

typedef int32_t (*fn)(void);

int32_t one(void)
    _ensures(return == 1)
{
    return 1;
}

void same_fn(fn *x)
    _ensures(*x == _old(*x))
{
}

int32_t still_called(void)
    _ensures(return == 1)
{
    fn g = one;
    same_fn(&g);
    return g();
}
