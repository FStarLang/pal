#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* A step inside an expression, `(_ghost_stmt(S), e)`, names an object where
 * it runs. A later step names it again where that step runs, after any store
 * in between, so each `_bad` twin below claims the value from before the
 * store and must fail. */

int32_t local_ok(void)
{
  int32_t x = 0;
  int32_t y = (_ghost_stmt(assert pure (Int32.v $(x) == 0)), 1);
  x = 5;
  _ghost_stmt(assert pure (Int32.v $(x) == 5));
  return y + x;
}

int32_t local_bad(void)
{
  int32_t x = 0;
  int32_t y = (_ghost_stmt(assert pure (Int32.v $(x) == 0)), 1);
  x = 5;
  _ghost_stmt(assert pure (Int32.v $(x) == 0));
  return y + x;
}

/* The statement form, for comparison. */
int32_t control_bad(void)
{
  int32_t x = 0;
  _ghost_stmt(assert pure (Int32.v $(x) == 0));
  x = 5;
  _ghost_stmt(assert pure (Int32.v $(x) == 0));
  return 0;
}

int32_t g;

int32_t global_ok(void)
  _requires(g == 0)
{
  int32_t y = (_ghost_stmt(assert pure (Int32.v $(g) == 0)), 1);
  g = 5;
  _ghost_stmt(assert pure (Int32.v $(g) == 5));
  return y;
}

int32_t global_bad(void)
  _requires(g == 0)
{
  int32_t y = (_ghost_stmt(assert pure (Int32.v $(g) == 0)), 1);
  g = 5;
  _ghost_stmt(assert pure (Int32.v $(g) == 0));
  return y;
}

struct counter { int32_t n; int32_t m; };

int32_t struct_ok(void)
{
  struct counter s = { 0, 0 };
  int32_t y = (_ghost_stmt(assert pure (Int32.v (Mkstruct_counter?.fld_n $(s)) == 0)), 1);
  s.n = 5;
  _ghost_stmt(assert pure (Int32.v (Mkstruct_counter?.fld_n $(s)) == 5));
  return y;
}

int32_t struct_bad(void)
{
  struct counter s = { 0, 0 };
  int32_t y = (_ghost_stmt(assert pure (Int32.v (Mkstruct_counter?.fld_n $(s)) == 0)), 1);
  s.n = 5;
  _ghost_stmt(assert pure (Int32.v (Mkstruct_counter?.fld_n $(s)) == 0));
  return y;
}

int32_t pointer_ok(void)
{
  int32_t a = 0, b = 1;
  int32_t *q = &a;
  int32_t y = (_ghost_stmt(assert pure ($(q) == $(&a))), 1);
  q = &b;
  _ghost_stmt(assert pure ($(q) == $(&b)));
  return y + *q;
}

int32_t pointer_bad(void)
{
  int32_t a = 0, b = 1;
  int32_t *q = &a;
  int32_t y = (_ghost_stmt(assert pure ($(q) == $(&a))), 1);
  q = &b;
  _ghost_stmt(assert pure ($(q) == $(&a)));
  return y + *q;
}

/* Two steps in one statement, with a store between them. */
bool two_ok(void)
{
  int32_t x = 0;
  bool r = (_ghost_stmt(assert pure (Int32.v $(x) == 0)), x = 5) > 0 &&
           (_ghost_stmt(assert pure (Int32.v $(x) == 5)), true);
  return r;
}

bool two_bad(void)
{
  int32_t x = 0;
  bool r = (_ghost_stmt(assert pure (Int32.v $(x) == 0)), x = 5) > 0 &&
           (_ghost_stmt(assert pure (Int32.v $(x) == 0)), true);
  return r;
}
