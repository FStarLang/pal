#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* An `_assert` or `_ghost_stmt` that cannot run where it stands is an error,
 * not dropped (#630). */

bool assert_operand(int32_t x)
{
  return x > 0 && (_assert(x > 5), true);
}

void statement(int32_t x)
{
  x > 0 && (_ghost_stmt(assert pure (Int32.v $(x) > 5)), true);
}

/* Nothing in the operand after a step is moved ahead of it. */
int32_t stmt_expr(void)
{
  int32_t x = 0;
  int32_t y = (_ghost_stmt(assert pure (Int32.v $(x) == 1)), ({ x = 1; x; }));
  return y;
}

void use(int32_t *q);

void compound_literal(void)
{
  int32_t x = 0;
  use((_ghost_stmt(assert pure (Int32.v $(x) == 1)), &(int32_t){ (x = 1) }));
}

/* A `pal_at_call` hint does not reach past a step to the call. */
int32_t id(int32_t v);

int32_t at_call(int32_t x)
{
  _ghost_stmt(pal_at_call assert pure (Int32.v $arg(0) == Int32.v $(x)));
  int32_t r = (_ghost_stmt(assert emp), id(x));
  return r;
}
