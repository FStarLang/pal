#include "pal.h"
#include <stdint.h>

/* A `_pure` function with no body here may read what its parameters reach,
   so it is not a function of their values: each `_assert` is false in C. */

struct S { uint32_t n; };
struct W { uint32_t *p; };
struct Handle;
struct In { uint32_t *p; };
struct Out { uint32_t n; struct In in; };
struct AP { uint32_t n; uint32_t *ps[1]; };

_pure uint32_t get(const struct S *s);       /* { return s->n; } */
_pure uint32_t deref(struct W w);            /* { return *w.p; } */
_pure uint32_t hget(const struct Handle *h); /* { return h->n; } */
void hinc(struct Handle *h);                 /* { h->n++; } */
_pure uint32_t nget(struct Out o);           /* { return *o.in.p; } */
_pure uint32_t aget(struct AP s);            /* { return *s.ps[0]; } */
void ainc(struct AP s);                      /* { (*s.ps[0])++; } */
_pal_admit _pure uint32_t peek(const struct S *s) { return s->n; }

void through_pointer(struct S *s)
{
    uint32_t a = get(s);
    s->n = a + 1;
    uint32_t b = get(s);
    _assert(a == b);
}

void through_field(struct W w)
{
    uint32_t a = deref(w);
    *w.p = a + 1;
    uint32_t b = deref(w);
    _assert(a == b);
}

void through_handle(struct Handle *h)
{
    uint32_t a = hget(h);
    hinc(h);
    uint32_t b = hget(h);
    _assert(a == b);
}

void through_nested(struct Out o)
{
    uint32_t a = nget(o);
    *o.in.p = a + 1;
    uint32_t b = nget(o);
    _assert(a == b);
}

void through_array_field(struct AP s)
{
    uint32_t a = aget(s);
    ainc(s);
    uint32_t b = aget(s);
    _assert(a == b);
}

void through_admitted(struct S *s)
{
    uint32_t a = peek(s);
    s->n = a + 1;
    uint32_t b = peek(s);
    _assert(a == b);
}

/* No pointer in the struct: still a term a specification may call. */
struct range { uint32_t lo; uint32_t hi; uint8_t tag[2]; };
_pure _Bool in_range(struct range r, uint32_t x);

uint32_t clamp(struct range r, uint32_t x)
    _ensures(in_range(r, x) ==> return == x)
{
    if (in_range(r, x))
        return x;
    return r.lo;
}
