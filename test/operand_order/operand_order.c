#include "pal.h"
#include <stdint.h>

/* Operands that C evaluates in no particular order, and that cannot affect one
   another, or that C does order. What is refused is in `operand_order_diag`. */

struct s { int32_t a; int32_t b; };
struct node { struct node *_plain next; int32_t v; int32_t w; };

int32_t counter;

int32_t rd(const int32_t *p) _ensures(return == *p) { return *p; }

void note(int32_t n, ...);

int32_t wr(int32_t *p) _ensures(*p == 7 && return == 0)
{
  *p = 7;
  return 0;
}

int32_t rd_kept(int32_t *p) _ensures(return == *p && *p == _old(*p))
{
  return *p;
}

void set_counter(void) _ensures(counter == 3) { counter = 3; }

int32_t rd_counter(void) _ensures(return == counter && counter == _old(counter))
{
  return counter;
}

int32_t add(int32_t a, int32_t b)
  _requires(a >= 0 && b >= 0 && a < 100 && b < 100)
  _ensures(return == a + b)
{
  return a + b;
}

int32_t calls_that_only_read(void)
  _ensures(return == 4)
{
  int32_t a = 1;
  return add(rd(&a), rd(&a)) + add(a, rd_kept(&a));
}

int32_t a_global_only_read(void)
  _requires(counter == 3)
  _ensures(return == 6)
{
  return rd_counter() + counter;
}

int32_t apart(void)
  _ensures(return == 1)
{
  int32_t a = 1;
  int32_t b = 2;
  int32_t r = rd(&a) + wr(&b);
  _assert(b == 7);
  return r;
}

int32_t apart_params(int32_t *p, int32_t *q)
  _requires(*p == 1)
  _ensures(return == 1 && *q == 7)
{
  return rd(p) + wr(q);
}

int32_t apart_members(struct s *p)
  _requires(p->a == 1)
  _ensures(return == 1 && p->b == 7)
{
  return p->a + wr(&p->b);
}

int32_t apart_elements(void)
  _ensures(return == 1)
{
  int32_t a[2] = {1, 2};
  return a[0] + wr(&a[1]);
}

void copied(_array int32_t *a, _array int32_t *b)
  _requires(a._length == 4 && b._length == 4 && b[1] == 5)
  _preserves(a._length == 4 && b._length == 4)
{
  int32_t i = 0;
  int32_t j = 1;
  a[i++] = b[j++];
  _assert(a[0] == 5);
  _assert(i == 1 && j == 2);
}

/* The store of an assignment comes after both of its operands. */
void stored_last(struct s *p)
  _ensures(p->a == 0 && p->b == 0)
{
  p->a = wr(&p->a);
  p->a += p->a;
  p->b = p->a;
}

int32_t sequence_points(int c)
{
  int32_t a = 1;
  int32_t n = 0;
  if (wr(&a) == 0 && a == 7)
    n = wr(&a) ? 0 : a;
  _assert(n == 7);
  return n;
}

/* A declarator is done with before the next one starts. */
struct s pair(int32_t a) _ensures(return.a == a)
{
  struct s r = {a, 0};
  return r;
}

void declarators(void)
{
  int32_t a = 1;
  int32_t y = wr(&a), z = pair(a).a;
  _assert(z == 7);
}

int32_t variadic(void)
{
  int32_t a = 1;
  int32_t b = 2;
  note(2, wr(&a), b);
  return 0;
}

#define TWICE(x) ({ int32_t x_ = (x); x_ + x_; })

int32_t statement_expression(int32_t n)
  _requires(n > 0 && n < 100)
  _ensures(return == 3 * n)
{
  int32_t a = 1;
  int32_t r = TWICE(n) + n;
  int32_t t = TWICE(wr(&a)) + 1;
  _assert(t == 1);
  return r;
}
