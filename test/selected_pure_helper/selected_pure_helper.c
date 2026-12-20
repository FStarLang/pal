#include "pal.h"
#include <stdbool.h>

/* A `_pure` helper whose body `--only-function` leaves out is still a term a
   contract can call: its body is checked in its own run (#606). */
struct S { int n; };

_pure bool same(const struct S *p, const struct S *q) { return p == q; }

void f(struct S *p, struct S *q) _requires(same(p, q)) { }
