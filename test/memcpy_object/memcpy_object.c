#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

/* #702: `memcpy` and `memmove` with no contract of the program's own copy a
   whole object, or the first elements of an array, for real. */

struct in { uint32_t x; uint8_t y; };
struct out { struct in in; uint32_t arr[4]; uint32_t k; };

void scalar(void)
{
    uint32_t a = 1, b = 2;
    memcpy(&a, &b, sizeof(a));
    _assert(a == 2 && b == 2);
}

void uninit_scalar(void)
{
    uint32_t a;
    uint32_t b = 2;
    memmove(&a, &b, sizeof(uint32_t));
    _assert(a == 2);
}

void record(struct in *p, const struct in *q)
    _ensures(p->x == _old(q->x) && p->y == _old(q->y))
{
    memcpy(p, q, sizeof(*p));
}

void field(struct out *p, const struct in *q)
    _ensures(p->in.x == _old(q->x) && p->k == _old(p->k))
{
    memcpy(&p->in, q, sizeof(p->in));
}

void element(void)
{
    uint32_t a[4] = {1, 2, 3, 4};
    uint32_t v = 9;
    memcpy(&a[1], &v, sizeof(v));
    _assert(a[0] == 1 && a[1] == 9);
    memcpy(&v, (void *)(uint8_t *)a, sizeof(v));
    _assert(v == 1);
}

void heap_object(const struct in *q)
{
    struct in *p = malloc(sizeof(struct in));
    if (!p) return;
    memcpy(p, q, sizeof(*p));
    _assert(p->x == q->x);
    free(p);
}

void whole_array(void)
{
    uint32_t a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8};
    uint32_t c[4];
    memcpy(a, b, sizeof(a));
    _assert(a[0] == 5 && a[3] == 8 && b[0] == 5);
    memcpy(&c, &a, sizeof(c));
    _assert(c[3] == 8);
}

void prefix(void)
{
    uint32_t a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8};
    memmove(&a[0], &b[0], 2 * sizeof(uint32_t));
    _assert(a[0] == 5 && a[1] == 6 && a[2] == 3 && a[3] == 4);
}

void array_field(struct out *p, _array const uint32_t *q)
    _requires(q._length == 4)
    _ensures(p->arr[1] == _old(q[1]) && p->k == _old(p->k))
{
    memcpy(p->arr, q, sizeof(p->arr));
}

void counted(_array uint32_t *d, _array const uint32_t *s, size_t n)
    _requires(d._length == n && s._length == n && n < 1000)
    _ensures(_forall(size_t i, i < n ==> d[i] == _old(s[i])))
{
    memcpy(d, s, n * sizeof(uint32_t));
}

void wide(_array wchar_t *d, _array const wchar_t *s, size_t n)
    _requires(d._length == n && s._length == n && n > 1 && n < 1000)
    _ensures(d[1] == _old(s[1]))
{
    wmemcpy(d, s, n);
}

void heap_array(_array const uint32_t *q, size_t n)
    _requires(q._length == n && n > 1 && n < 100)
{
    uint32_t *p = malloc(n * sizeof(uint32_t));
    if (!p) return;
    memcpy(p, q, n * sizeof(uint32_t));
    _assert(p[1] == q[1]);
    free(p);
}

void in_arms(int32_t c)
{
    uint32_t a[2] = {1, 1}, b[2] = {2, 2};
    uint32_t v = 1;
    if (c > 0) {
        memcpy(a, b, sizeof(a));
    } else {
        a[0] = 2;
    }
    _assert(a[0] == 2);
    switch (c) {
    case 1: memcpy(&v, &b[0], sizeof(v)); break;
    default: v = 2; break;
    }
    _assert(v == 2);
}

/* A contract, however weak, is the author's word on what is written; `NULL`
   and a `const void *` leave nothing to write. */
void keeps(void *p) _ensures(true);
void clear(void *p);
void look(const void *p);

void no_write(void)
{
    uint32_t a = 1;
    keeps(&a);
    clear(NULL);
    look(&a);
    _assert(a == 1);
}

/* Into a heap block, whichever local holds it. */
void heap_then_move(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    memcpy(b, s, 4 * sizeof(int32_t));
    int32_t *c = b;
    b = NULL;
    int32_t x = c[2];
    _assert(x == 3);
    free(c);
}
void heap_zeroed(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = calloc(4, sizeof(int32_t));
    if (!b) return;
    memmove(b, s, 4 * sizeof(int32_t));
    int32_t x = b[1];
    _assert(x == 2);
    free(b);
}
void heap_zeroed_loop(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = calloc(4, sizeof(int32_t));
    if (!b) return;
    for (size_t i = 0; i < 2; i++) _invariant(i <= 2) { memmove(b, s, 4 * sizeof(int32_t)); }
    free(b);
}
void heap_loop(void) {
    int32_t s[4] = {1,2,3,4};
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    for (size_t i = 0; i < 2; i++) _invariant(i <= 2) { memcpy(b, s, 4 * sizeof(int32_t)); }
    free(b);
}
void heap_to_heap(void) {
    int32_t *a = calloc(4, sizeof(int32_t));
    if (!a) return;
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) { free(a); return; }
    memcpy(b, a, 4 * sizeof(int32_t));
    int32_t x = b[1];
    _assert(x == 0);
    free(b); free(a);
}
