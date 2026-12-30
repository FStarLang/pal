#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* #702: each of these claims a value `memcpy` or `memmove` has replaced, or
   copies out of bounds, and must fail. */

struct in { uint32_t x; uint8_t y; };
struct out { struct in in; uint32_t arr[4]; };

void bad_scalar(void)
{
    uint32_t a = 1, b = 2;
    memcpy(&a, &b, sizeof(a));
    _assert(a == 1);
}

void bad_alias(void)
{
    uint32_t a = 1, b = 2;
    uint32_t *p = &a;
    memcpy((void *)(uint8_t *)p, &b, sizeof(a));
    _assert(a == 1);
}

void bad_struct(void)
{
    struct in a = {1, 2}, b = {3, 4};
    memmove(&a, &b, sizeof(a));
    _assert(a.x == 1);
}

void bad_field(struct out *p, const struct in *q)
    _ensures(p->in.x == _old(p->in.x))
{
    memcpy(&p->in, q, sizeof(p->in));
}

void bad_array_field(struct out *p, _array const uint32_t *q)
    _requires(q._length == 4)
    _ensures(p->arr[1] == _old(p->arr[1]))
{
    memcpy(p->arr, q, sizeof(p->arr));
}

void bad_element(void)
{
    uint32_t a[4] = {1, 2, 3, 4}, v = 9;
    memcpy(&a[1], &v, sizeof(v));
    _assert(a[1] == 2);
}

void bad_array(void)
{
    uint32_t a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8};
    memcpy(a, b, sizeof(a));
    _assert(a[0] == 1);
}

void bad_past_prefix(void)
{
    uint32_t a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8};
    memcpy(a, b, 2 * sizeof(uint32_t));
    _assert(a[2] == 7);
}

void bad_param_array(_array uint32_t *d, _array const uint32_t *s, size_t n)
    _requires(d._length == n && s._length == n && n > 0 && n < 1000)
    _ensures(d[0] == _old(d[0]))
{
    memcpy(d, s, n * sizeof(uint32_t));
}

void bad_heap(void)
{
    uint32_t b = 2;
    uint32_t *p = malloc(sizeof(uint32_t));
    if (!p) return;
    *p = 1;
    memcpy(p, &b, sizeof(b));
    _assert(*p == 1);
    free(p);
}

void bad_if(int32_t c)
{
    uint32_t a[2] = {1, 1}, b[2] = {2, 2};
    if (c) memcpy(a, b, sizeof(a));
    _assert(a[0] == 1);
}

void bad_switch(int32_t c)
{
    uint32_t a = 1, b = 2;
    switch (c) {
    case 1: memcpy(&a, &b, sizeof(a)); break;
    default: break;
    }
    _assert(a == 1);
}

void bad_loop(void)
{
    uint32_t a[2] = {1, 1}, b[2] = {2, 2};
    for (uint32_t i = 0; i < 3; i++)
        _invariant(i <= 3)
    {
        memcpy(a, b, sizeof(a));
    }
    _assert(a[0] == 1);
}

void bad_goto(int32_t c)
{
    uint32_t a[2] = {1, 1}, b[2] = {2, 2};
    if (c) goto out;
    memcpy(a, b, sizeof(a));
out:
    _assert(a[0] == 1);
}

void bad_too_far(void)
{
    uint32_t a[2] = {1, 1}, b[4] = {2, 2, 3, 3};
    memcpy(a, b, sizeof(b));
}

void bad_heap_copy(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = calloc(4, sizeof(int32_t));
    if (!b) return;
    int32_t *c = b;
    memcpy(b, s, 4 * sizeof(int32_t));
    int32_t x = c[1];
    _assert(x == 0);
    free(b);
}
void bad_heap_loop(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = calloc(4, sizeof(int32_t));
    if (!b) return;
    for (size_t i = 0; i < 2; i++) _invariant(i <= 2) { memmove(b, s, 4 * sizeof(int32_t)); }
    int32_t x = b[1];
    _assert(x == 0);
    free(b);
}
void bad_heap_unwritten(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    memcpy(b, s, 2 * sizeof(int32_t));
    int32_t x = b[3];
    free(b);
}
void bad_heap_kept(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    b[3] = 7;
    memcpy(b, s, 2 * sizeof(int32_t));
    int32_t x = b[3];
    _assert(x == 8);
    free(b);
}
