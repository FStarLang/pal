#include <stdint.h>
#include <stdlib.h>
#include "pal.h"

struct S { int32_t *p; int32_t n; };
struct NF { _nullable int32_t *maybe; int32_t n; };

/* No contract; defined in another translation unit. */
void touch_nf(const struct NF *s);   /* e.g. { *s->maybe = 0; } */
