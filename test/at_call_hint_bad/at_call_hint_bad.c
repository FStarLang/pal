#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* Each function misplaces a `pal_at_call` hint or a `$arg`. */

bool flag(int32_t v);
int32_t f(int32_t v);
void g(int32_t a, int32_t b);
_pure int32_t pf(int32_t v) _ensures(return == v);

/* A condition's outermost expression is not a call to run the hint at. */
void in_if(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  if (flag(x)) {
    g(x, x);
  }
}

void in_while(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  while (flag(x)) {
  }
}

void in_switch(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  switch (f(x)) {
  case 0:
    break;
  default:
    break;
  }
}

/* Nor is a short-circuit or conditional operand. */
bool in_and(int32_t x)
{
  bool r;
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  r = flag(x) && flag(x);
  return r;
}

int32_t in_cond(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  return flag(x) ? f(x) : x;
}

/* A label is reached by its `goto`s too, not only from the hint. */
void before_label(int32_t x)
{
  if (x == 0)
    goto out;
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
out:
  g(x, x);
}

/* A call to a `_pure` function is a term, not a call. */
int32_t pure_call(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  return pf(x);
}

/* Only one hint may wait for its call. */
void twice(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  _ghost_stmt(pal_at_call assert (pure ($arg(1) == x)));
  g(x, x);
}

/* No call follows the hint in its block. */
void unused(int32_t x)
{
  if (x == 0) {
    _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  }
  g(x, x);
}

int32_t unused_end(int32_t x)
{
  g(x, x);
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  return x;
}

/* `g` has two arguments. */
void out_of_range(int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(2) == x)));
  g(x, x);
}

/* `$arg` outside a hint has no call to name an argument of. */
void outside(int32_t x)
{
  _ghost_stmt(assert (pure ($arg(0) == x)));
  g(x, x);
}

int32_t in_spec(int32_t x)
  _ensures(_inline_pulse($arg(0) == $(x)))
{
  return x;
}

/* An indirect call. */
void indirect(void (*h)(int32_t, int32_t), int32_t x)
{
  _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  h(x, x);
}

/* Nor at the end of a loop body. */
void unused_loop(int32_t x)
{
  while (flag(x)) {
    _ghost_stmt(pal_at_call assert (pure ($arg(0) == x)));
  }
  g(x, x);
}
