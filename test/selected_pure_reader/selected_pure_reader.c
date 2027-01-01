#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* #733: whether a `_pure` function whose body `--only-function` leaves out is
   a term depends on that body, as it does when the body is translated. */
struct S { int32_t n; };
int32_t glob;

/* Terms, which a contract can call. */
_pure bool same(const struct S *p, const struct S *q) { return p == q; }
_pure int32_t twice(int32_t a)
    _requires(0 <= a && a < 100)
{
    int32_t b = a + a;
    return b;
}
_pure _rec uint32_t down(uint32_t n)
    _decreases(n)
{
    return n == 0 ? 0 : down(n - 1);
}

/* These read memory, so each call may give another result. */
_pure int32_t rd(const int32_t *a) _ensures(return == *a) { return *a; }
_pure int32_t rg(void)
    _requires(_live(glob)) _ensures(_live(glob))
    _ensures(return == glob && glob == _old(glob))
{
    return glob;
}

void use_same(struct S *p, struct S *q) _requires(same(p, q)) { }

int32_t use_twice(int32_t a)
    _requires(0 <= a && a < 100)
    _ensures(0 <= a && a < 100 && return == twice(a))
{
    return twice(a);
}

uint32_t use_down(uint32_t a) _ensures(return == down(a))
{
    return down(a);
}

int32_t use_rd(int32_t *a) _ensures(return == 7)
{
    rd(a);
    *a = 7;
    return rd(a);
}

int32_t use_rg(void)
    _requires(_live(glob)) _ensures(_live(glob)) _ensures(return == 7)
{
    rg();
    glob = 7;
    return rg();
}
