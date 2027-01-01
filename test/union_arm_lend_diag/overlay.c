#include "pal.h"

/* An overlay union held read-only gets its bytes back from a read-only
   callee only at half the permission, and an `_owning` member whose
   ownership holds more than scalars has no half to lend with them. */

struct ctx { int count; };
struct P { struct ctx *ctx; int seq; };
struct B { long z; };
union _overlay R { _owning struct P params; struct B b; };

int get_count(const struct P *p) { return p->ctx->count; }
int peek(const union R *r) _requires(r->params._active) { return get_count(&r->params); }
