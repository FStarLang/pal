#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* A `pal_after` step runs once the operand after it in a comma has been
 * evaluated, so it stands only in a comma whose value is used, before a plain
 * step. */

bool check(int32_t *q);

void statement(int32_t *p)
{
  _ghost_stmt(pal_after assert emp);
  check(p);
}

void comma_statement(int32_t *p)
{
  _ghost_stmt(pal_after assert emp), check(p);
}

bool empty(int32_t *p)
{
  return *p > 0 && (_ghost_stmt(pal_after), check(p));
}

bool twice(int32_t *p)
{
  return *p > 0 && (_ghost_stmt(pal_after pal_after assert emp), check(p));
}

int32_t witness(int32_t (*fp)(int32_t))
{
  return (_ghost_stmt(pal_after $witness (hide (41ul, 42ul))), fp(41));
}

int32_t next_if(int32_t x)
{
  return (_ghost_stmt(pal_after pal_next_if requires emp ensures emp), x > 0 ? 1 : 0);
}

/* A run of steps stops at the first operand that is not one. */
bool not_a_step(int32_t *p)
{
  return *p > 0 && (_ghost_stmt(assert emp), (void)0, _ghost_stmt(pal_after assert emp), check(p));
}

/* A comma whose value is dropped is split into statements. */
void void_cast(int32_t *p)
{
  (void)(_ghost_stmt(pal_after assert emp), check(p));
}

int32_t for_increment(void)
{
  int32_t i;
  for (i = 0; i < 3; (_ghost_stmt(pal_after assert pure (Int32.v $(i) > 0)), i++))
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
  }
  return i;
}
