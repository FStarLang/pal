/* Test: `T *const p` fixes the pointer, not the pointee. The function may
 * write `*p`, so the parameter owns it like any `T *`, rather than borrowing
 * it as `const T *` would. */

#include "pal.h"
#include <stdint.h>

struct cell {
  int32_t n;
  int32_t m;
};

void set_const_ptr(struct cell *const c) _ensures(c->n == 7 && c->m == _old(c->m)) {
  c->n = 7;
}

void caller(struct cell *c) _ensures(c->n == 7) {
  set_const_ptr(c);
}
