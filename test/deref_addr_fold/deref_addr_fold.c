/* Test: `*&e` is the lvalue `e` (C11 6.5.3.2p3), so `*&p->f`, as a macro
 * taking the address of its operand produces, is an ordinary field access,
 * both read and written. */

#include "pal.h"
#include <stdint.h>

struct cell {
  int32_t n;
  int32_t m;
};

#define FIELD(x) (*&(x))

int32_t read_through_addr(const struct cell *c) _ensures(return == c->m) {
  return FIELD(c->m);
}

void write_through_addr(struct cell *c) _ensures(c->n == 3 && c->m == _old(c->m)) {
  FIELD(c->n) = 3;
}
