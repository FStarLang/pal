// Refinements on a body-less `_pure` function's parameter that a term cannot
// require: the function is no term, and a specification may not call it. Where
// the `fn` in its place cannot state the refinement either, it is refused.

#include "pal.h"
#include <stdint.h>

struct _refine(this.n < 100) box { uint32_t n; };
struct boxes { struct box a[3]; };
struct _refine_value(uint32_t v, v == this.n && v < 100) valued { uint32_t n; };
struct valueds { struct valued a[3]; };

_pure uint32_t through(_refine(*this < 100) uint32_t *p) _ensures(return == 1);
_pure uint32_t target(struct box *p) _ensures(return == 1);
_pure uint32_t elements(struct boxes x) _ensures(return == 1);
_pure uint32_t bound(struct valueds x) _ensures(return == 1);

void use_through(uint32_t *p) _requires(*p < 100) { _assert(through(p) == 1); }
void use_target(struct box *p) { _assert(target(p) == 1); }
