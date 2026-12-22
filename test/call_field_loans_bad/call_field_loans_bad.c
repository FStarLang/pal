// A pointer field passed to an `_out` parameter beside a field loan is not
// read early with the scalar arguments: it keeps the check it has without the
// loan, and is rejected as it is there.
#include "pal.h"

struct S { _core_ref int *p; int a; };

void o(int *dst, _out int *r) { *dst = 1; *r = 2; }

void out_ptr_field(struct S *s, struct S *t) { o(&s->a, t->p); }
