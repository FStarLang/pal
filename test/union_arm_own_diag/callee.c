#include "pal.h"

/* #625: only a contract asks callers for a member's ownership, so a body that
   needs it is refused here rather than trusted by `caller.c`. */

struct A { int *p; int x; };
struct B { long z; };
union U { struct A a; struct B b; };

void bump(union U *u) _requires(u->a._active) { *u->a.p = 7; }
