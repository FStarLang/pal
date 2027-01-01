#include "lend.h"

/* `(_ghost_stmt(pal_after S), e)` runs `S` once `e` has been evaluated, and
 * its value is `e`'s: a step can settle what a call in an operand of `&&`,
 * `||` or `?:` left lent, before the operands join (#630). */

/* The issue's `f1`. */
bool f1(int32_t *p)
{
  bool r = *p > 0 && (_ghost_stmt(H.lend $(p)), _ghost_stmt(pal_after H.settle $(p)), check(p));
  return r;
}

/* Each step in its own comma, and parenthesised. */
bool nested(int32_t *p)
{
  bool r = *p > 0 && ((_ghost_stmt(H.lend $(p)), ((_ghost_stmt(pal_after H.settle $(p)), check(p)))));
  return r;
}

typedef int32_t i32;

bool in_or(i32 *const p)
{
  return *p <= 0 || CHECK_LENT(p);
}

bool in_chain(int32_t *p)
{
  return *p > 0 && *p < 100 && (bool)CHECK_LENT(p);
}

int32_t in_cond(int32_t *p)
{
  int32_t r = *p > 0 ? (int32_t)CHECK_LENT(p) : *p < -5 ? 2 * !CHECK_LENT(p) : 0;
  return r;
}

int32_t in_if(int32_t *p)
{
  {
    if (!(*p > 0 && CHECK_LENT(p)))
      return 0;
  }
  return 1;
}

int32_t in_switch(int32_t *p)
{
  switch ((_ghost_stmt(H.lend $(p)), _ghost_stmt(pal_after H.settle $(p)), (int32_t)check(p))) {
  case 0:
    return *p;
  default:
    return 1;
  }
}

int32_t in_goto(int32_t *p)
{
  int32_t r = 0;
  if (*p < 0 || CHECK_LENT(p))
    goto out;
  r = *p;
out:
  return r;
}

int32_t in_loop(int32_t *p, int32_t n)
  _requires(n >= 0)
{
  int32_t i = 0;
  while (i < n && CHECK_LENT(p))
    _invariant(_live(i) && _live(*p) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

int32_t in_for(int32_t *p, int32_t n)
  _requires(n >= 0)
{
  int32_t i;
  for (i = 0; i < n && *p != 7 && CHECK_LENT(p); i++)
    _invariant(_live(i) && _live(*p) && 0 <= i && i <= n)
  {
  }
  return i;
}

int32_t in_do_while(int32_t *p)
{
  int32_t i = 0;
  do
    _invariant(_live(i) && _live(*p) && 0 <= i && i <= 1)
  {
    i = 1;
  } while (*p > 0 && i < 1 && CHECK_LENT(p));
  return i;
}

/* A local, a global and a call through a function pointer. */
bool local(int32_t x)
{
  int32_t v = x;
  bool r = v > 0 && CHECK_LENT(&v);
  return r;
}

int32_t level;

bool global(void)
{
  return level > 0 && CHECK_LENT(&level);
}

bool indirect(int32_t *p)
{
  bool (*fp)(int32_t *) = check;
  return *p > 0 && (_ghost_stmt(H.lend $(p)), _ghost_stmt(pal_after H.settle $(p)), fp(p));
}

/* The step sees the state after its operand. */
int32_t sees_after(void)
{
  int32_t x = 0;
  int32_t y = (_ghost_stmt(pal_after assert pure (Int32.v $(x) == 1)), x = 1);
  return y;
}

struct counter { int32_t n; int32_t m; };

int32_t field(struct counter *c)
{
  return (_ghost_stmt(pal_after assert pure (Int32.v $(c->n) == 5)), c->n = 5);
}

int32_t element(_array int32_t *a, uint32_t i)
  _requires(a._length == 4 && i < 4)
{
  return (_ghost_stmt(pal_after assert pure (Int32.v $(a[i]) == 6)), a[i] = 6);
}

/* The value is the operand's. */
int32_t value(int32_t x)
  _requires(x < 100)
  _ensures(return == x + 1)
{
  return (_ghost_stmt(pal_after assert pure (Int32.v $(x) < 100)), x + 1);
}

/* The step runs only when its operand does. */
bool only_when_run(int32_t x)
{
  return x > 0 && (_ghost_stmt(pal_after assert pure (Int32.v $(x) > 0)), true);
}

/* Must fail: the step runs after the assignment, not before it. */
int32_t sees_after_bad(void)
{
  int32_t x = 0;
  int32_t y = (_ghost_stmt(pal_after assert pure (Int32.v $(x) == 0)), x = 1);
  return y;
}

/* Must fail: a step before and a step after name `x` at different points. */
int32_t before_and_after_bad(void)
{
  int32_t x = 0;
  int32_t y = (_ghost_stmt(assert pure (Int32.v $(x) == 0)),
               _ghost_stmt(pal_after assert pure (Int32.v $(x) == 0)), x = 1);
  return y;
}

/* Must fail: the step sees the field after the store. */
int32_t field_bad(struct counter *c)
  _requires(c->n == 0)
{
  return (_ghost_stmt(pal_after assert pure (Int32.v $(c->n) == 0)), c->n = 5);
}

/* Must fail: the step sees the element after the store. */
int32_t element_bad(_array int32_t *a, uint32_t i)
  _requires(a._length == 4 && i < 4 && a[i] == 0)
{
  return (_ghost_stmt(pal_after assert pure (Int32.v $(a[i]) == 0)), a[i] = 6);
}

/* Must fail: the value is the operand's. */
int32_t value_bad(int32_t x)
  _requires(x < 100)
  _ensures(return == x)
{
  return (_ghost_stmt(pal_after assert pure (Int32.v $(x) < 100)), x + 1);
}

/* Must fail: in `||` the operand runs when `x > 0` is false. */
bool only_when_run_bad(int32_t x)
{
  return x > 0 || (_ghost_stmt(pal_after assert pure (Int32.v $(x) > 0)), true);
}

/* A later `pal_after` step runs before an earlier one: `*p` is read, lent,
 * then settled. */
int32_t brackets(int32_t *p)
{
  return (_ghost_stmt(pal_after H.settle $(p)), _ghost_stmt(pal_after H.lend $(p)), *p);
}

/* Must fail: settled before it is lent. */
int32_t brackets_bad(int32_t *p)
{
  return (_ghost_stmt(pal_after H.lend $(p)), _ghost_stmt(pal_after H.settle $(p)), *p);
}

/* Where a comma's value is dropped, it is split into statements, and
 * `e, _ghost_stmt(S)` runs `S` after `e`, as the message for a `pal_after`
 * step there advises. */
int32_t for_incr_ok(void)
{
  int32_t i;
  for (i = 0; i < 3; i++, _ghost_stmt(assert pure (Int32.v $(i) > 0)))
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
  }
  return i;
}

/* Must fail: the last increment makes `i` 3. */
int32_t for_incr_last_bad(void)
{
  int32_t i;
  for (i = 0; i < 3; i++, _ghost_stmt(assert pure (Int32.v $(i) < 3)))
    _invariant(_live(i) && 0 <= i && i <= 3)
  {
  }
  return i;
}

bool lend_void_ok(int32_t *p)
{
  (void)(_ghost_stmt(H.lend $(p)), check(p), _ghost_stmt(H.settle $(p)));
  return *p > 0;
}

/* A `pal_after` step's `let` in a loop or `if` condition is the author's,
 * and is checked each time the condition runs, after its operand. */
int32_t after_while_ok(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(pal_after let h : squash (Int32.v $(i) <= 10) = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: `False` is not proved. */
int32_t after_while_bad(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(pal_after let u : squash False = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: the last evaluation, the one that exits, has `i` at 10. */
int32_t after_while_exit_bad(void)
{
  int32_t i = 0;
  while ((_ghost_stmt(pal_after let h : squash (Int32.v $(i) < 10) = ()), i < 10))
    _invariant(_live(i) && 0 <= i && i <= 10)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: the operand runs while `i < n`. */
int32_t after_and_bad(int32_t n)
  _requires(n >= 0 && n < 10)
{
  int32_t i = 0;
  while (i < n && (_ghost_stmt(pal_after let u : squash False = ()), true))
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

/* Must fail: the operand runs when `n > 3`. */
int32_t after_if_bad(int32_t n)
{
  int32_t r = 0;
  if (n > 3 && (_ghost_stmt(pal_after let u : squash False = ()), n < 100))
    r = 1;
  return r;
}
