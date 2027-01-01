#include "pal.h"
#include <stdint.h>

/* Every function here has an expression whose value depends on an order that
   C leaves open. */

struct s { int32_t a; int32_t b; };
struct node { struct node *_plain next; int32_t v; int32_t w; };
typedef int32_t (*fn)(int32_t *p);

int32_t counter;

int32_t rd(const int32_t *p) _ensures(return == *p) { return *p; }

void note(int32_t n, ...);

int32_t wr(int32_t *p) _ensures(*p == 7 && return == 0)
{
  *p = 7;
  return 0;
}

int32_t first(int32_t a, int32_t b) _ensures(return == a) { return a; }

int32_t set_counter(void) _ensures(counter == 7 && return == 0)
{
  counter = 7;
  return 0;
}

int32_t arguments(void) _ensures(return == 1)
{
  int32_t a = 1;
  return first(rd(&a), wr(&a));
}

int32_t operands(void) _ensures(return == 1)
{
  int32_t a = 1;
  return rd(&a) + wr(&a);
}

int32_t assigned_operand(void) _ensures(return == 1)
{
  int32_t a = 1;
  return first(a, a = 2);
}

int32_t global(void) _requires(counter == 1) _ensures(return == 1)
{
  return counter + set_counter();
}

int32_t aliased(void) _ensures(return == 1)
{
  int32_t a = 1;
  int32_t *p = &a;
  return *p + wr(&a);
}

int32_t linked(_plain struct node *n, struct node *m)
{
  return m->v + (n->v = 3);
}

int32_t through_pointer(fn f)
{
  int32_t a = 1;
  return a + f(&a);
}

void subscripts(_array int32_t *a)
  _requires(a._length == 4)
  _preserves(a._length == 4)
{
  int32_t i = 0;
  a[i] = i++;
}

void stored_twice(void)
{
  int32_t i = 0;
  i = i++;
}

int32_t dropped_arguments(void)
{
  int32_t a = 1;
  note(2, rd(&a), wr(&a));
  return 0;
}

struct s initializers(void)
{
  int32_t i = 0;
  struct s x = {i, i++};
  return x;
}

void in_condition(void)
{
  int32_t a = 0;
  while (a + wr(&a))
    _invariant(_live(a))
  {
  }
}

int32_t statement_expression(void)
{
  int32_t a = 1;
  int32_t r = rd(&a) + ({ wr(&a); 1; });
  return r;
}
