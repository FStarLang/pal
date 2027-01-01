#include "pal.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

// A conversion that drops bits of an address may make two different pointers
// equal, so none of these says which pointer is left behind.

void same_truth(int32_t **x, _plain int32_t *o)
    _requires(*x != 0 && o != 0)
    _ensures((bool)*x == (bool)_old(*x))
{
    *x = o;
}

void replaced(_plain int32_t *o)
    _requires(o != 0)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    same_truth(&b, o);
    free(b);
}

void same_low_byte(int32_t **x)
    _ensures((uint8_t)(uintptr_t)*x == (uint8_t)(uintptr_t)_old(*x));

void low_byte(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    same_low_byte(&b);
    free(b);
}

void same_old_byte(int32_t **x)
    _ensures((uintptr_t)*x == _old((uint8_t)(uintptr_t)*x));

void old_byte(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    same_old_byte(&b);
    free(b);
}

typedef int32_t (*fn)(void);

int32_t one(void)
    _ensures(return == 1)
{
    return 1;
}

void same_fn_truth(fn *x)
    _ensures((bool)*x == (bool)_old(*x));

int32_t replaced_fn(void)
    _ensures(return == 1)
{
    fn g = one;
    same_fn_truth(&g);
    return g();
}

// Nor is such a pointer a second name for the block or the object.

void truncated_copy(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *c = (int32_t *)(uintptr_t)(uint8_t)(uintptr_t)b;
    free(c);
}

void truncated_alias(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    int32_t *q = (int32_t *)(uintptr_t)(uint8_t)(uintptr_t)p;
    *q = 5;
    _assert(x == 5);
}
