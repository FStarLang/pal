// Test: the integer stored in a local before the cast back (#641). A local
// that nothing changes and no jump enters past holds the address it was
// initialised with at every read. This is a second translation unit using
// the header of `ptr_int_offset.c`.

#include "ptr_int_offset.h"

int stored(int *p)
    _requires(*p == 1)
    _ensures(return == 1)
{
    uintptr_t n = (uintptr_t)p;
    return *(int *)n;
}

/* Through two locals, one `const`, with an offset, via a typedef. */
int stored_offset(struct pair *s)
    _requires(s->b == 2)
    _ensures(return == 2)
{
    const addr_t base = (addr_t)s;
    addr_t fb = base + offsetof(struct pair, b);
    return *(int32_t *)fb;
}

int stored_offset_bad(struct pair *s)
    _requires(s->a == 1 && s->b == 2)
    _ensures(return == 1)
{
    const addr_t base = (addr_t)s;
    addr_t fb = base + offsetof(struct pair, b);
    return *(int32_t *)fb;
}

/* Declared in a `case`'s block, which no other label enters. */
int stored_switch(struct pair *s, int k)
    _requires(s->a == 1 && s->b == 2)
    _ensures(return == (k == 0 ? 1 : 2))
{
    switch (k) {
    case 0: {
        uintptr_t n = (uintptr_t)s;
        return *(int32_t *)n;
    }
    default: {
        uintptr_t n = (uintptr_t)s + offsetof(struct pair, b);
        return *(int32_t *)n;
    }
    }
}

/* Read in a `switch` after the declaration, whose `case`s are its own. */
int stored_then_switch(struct pair *s, int k)
    _requires(s->a == 1 && s->b == 2)
    _ensures(return == (k == 0 ? 2 : 1))
{
    uintptr_t n = (uintptr_t)s + offsetof(struct pair, b);
    switch (k) {
    case 0:
        return *(int32_t *)n;
    default:
        return s->a;
    }
}

/* Read in a loop, where it is the same every time round. */
int stored_loop(_array int32_t *a, int32_t k)
    _requires(a._length == 2 && a[1] == 3 && 0 <= k && k <= 10)
    _ensures(return == 3 * k)
{
    uintptr_t n = (uintptr_t)a + sizeof(int32_t);
    int32_t sum = 0;
    for (int32_t i = 0; i < k; i++)
        _invariant(_live(i) && _live(sum) && 0 <= i && i <= k && sum == 3 * i &&
                   a._length == 2 && a[1] == 3)
    {
        sum += *(int32_t *)n;
    }
    return sum;
}

int stored_loop_bad(_array int32_t *a, int32_t k)
    _requires(a._length == 2 && a[0] == 3 && a[1] == 4 && 0 <= k && k <= 10)
    _ensures(return == 3 * k)
{
    uintptr_t n = (uintptr_t)a + sizeof(int32_t);
    int32_t sum = 0;
    for (int32_t i = 0; i < k; i++)
        _invariant(_live(i) && _live(sum) && 0 <= i && i <= k &&
                   sum == 4 * i && a._length == 2 && a[1] == 4)
    {
        sum += *(int32_t *)n;
    }
    return sum;
}

/* Declared in a `for`. */
int32_t stored_for(_array int32_t *a, int32_t k)
    _requires(a._length == 2 && a[1] == 3 && 0 <= k && k <= 10)
    _ensures(return == 3 * k)
{
    int32_t sum = 0;
    int32_t i = 0;
    for (uintptr_t n = (uintptr_t)a + sizeof(int32_t); i < k; i++)
        _invariant(_live(i) && _live(sum) && 0 <= i && i <= k && sum == 3 * i &&
                   a._length == 2 && a[1] == 3)
    {
        sum += *(int32_t *)n;
    }
    return sum;
}

int32_t stored_for_bad(_array int32_t *a, int32_t k)
    _requires(a._length == 2 && a[0] == 3 && a[1] == 4 && 0 <= k && k <= 10)
    _ensures(return == 3 * k)
{
    int32_t sum = 0;
    int32_t i = 0;
    for (uintptr_t n = (uintptr_t)a + sizeof(int32_t); i < k; i++)
        _invariant(_live(i) && _live(sum) && 0 <= i && i <= k && sum == 4 * i &&
                   a._length == 2 && a[1] == 4)
    {
        sum += *(int32_t *)n;
    }
    return sum;
}
