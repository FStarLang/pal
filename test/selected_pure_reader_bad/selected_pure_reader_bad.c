#include "pal.h"
#include <stdint.h>

/* #733: a `_pure` function that reads memory is no term when its body is left
   out by `--only-function`: a write between two calls changes the result. */
struct S { int32_t n; };
int32_t glob;

_pure int32_t rd(const int32_t *a) { return *a; }
_pure int32_t rs(const struct S *a) { return a->n; }
_pure int32_t rg(void) _requires(_live(glob)) _ensures(_live(glob)) { return glob; }
/* Reads through another function. */
_pure int32_t via(const int32_t *a) { return rd(a); }

void use_rd(int32_t *a)
{
    int32_t r = rd(a);
    *a = 7;
    int32_t q = rd(a);
    _assert(r == q);
}

void use_rs(struct S *a)
{
    int32_t r = rs(a);
    a->n = 7;
    int32_t q = rs(a);
    _assert(r == q);
}

void use_rg(void) _requires(_live(glob)) _ensures(_live(glob))
{
    int32_t r = rg();
    glob = 7;
    int32_t q = rg();
    _assert(r == q);
}

void use_via(int32_t *a)
{
    int32_t r = via(a);
    *a = 7;
    int32_t q = via(a);
    _assert(r == q);
}
