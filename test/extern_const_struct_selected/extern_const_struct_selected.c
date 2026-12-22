/* #608: a body `--only-function` leaves out is checked in a run of its own,
 * against the contract its declaration has there, so callers get that same
 * contract rather than only what C's `const` protects. */

#include "pal.h"

struct S { int *p; int n; };

void look(const struct S *s)
{
    int x = *s->p;
}

int caller(struct S *s)
    _requires(*s->p == 1)
    _ensures(return == 1)
{
    look(s);
    return *s->p;
}
