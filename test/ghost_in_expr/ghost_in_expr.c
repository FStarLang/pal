#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* `(_ghost_stmt(...), e)` runs the step where C evaluates it: in an operand
 * of `&&`, `||` or `?:`, only once the operands before it have decided (#630). */

_include_pulse(G,
  let token (x: Int32.t) : slprop = pure (Int32.v x > 0)

  ghost fn mint (x: Int32.t)
    requires pure (Int32.v x > 0)
    ensures token x
  { fold (token x) }
)

bool spend(int32_t x)
  _requires(_inline_pulse(G.token $(x)));

bool in_and(int32_t x)
{
  return x > 0 && (_ghost_stmt(G.mint $(x)), spend(x));
}

bool in_or(int32_t x)
{
  return x <= 0 || (_ghost_stmt(G.mint $(x)), spend(x));
}

bool in_cond(int32_t x)
{
  int32_t y = x;
  bool r = y > 0 ? (_ghost_stmt(G.mint $(y)), spend(y)) : false;
  return r;
}

int32_t in_loop(int32_t n)
  _requires(n >= 0)
{
  int32_t i = 0;
  while (i < n && (_ghost_stmt(G.mint $(n)), spend(n)))
    _invariant(_live(i) && 0 <= i && i <= n)
  {
    i = i + 1;
  }
  return i;
}

/* A `do`/`while` condition runs after the body, where `i` is 1. */
int32_t in_do_while(void)
{
  int32_t i = 0;
  do
    _invariant(_live(i) && 0 <= i && i <= 1)
  {
    i = 1;
  } while ((_ghost_stmt(assert pure (Int32.v $(i) == 1)), i < 0));
  return i;
}

/* A field reached by a byte offset behind a step is still the field. */
struct two { int32_t a; int32_t b; };

int32_t byte_field(struct two *q, int32_t x)
  _requires(x > 0)
  _ensures(_inline_pulse(G.token $(x)))
{
  return (_ghost_stmt(G.mint $(x)), *(int32_t *)((char *)q + 4));
}

/* A step inside an expression grants access to what it names, as the
 * statement form does. */
int32_t granted(_plain int32_t *q)
{
  int32_t v = (_ghost_stmt(assume (exists* v. int32_t_pts_to $(q) 1.0R v)), *q);
  return (_ghost_stmt(drop_ (exists* v. int32_t_pts_to $(q) 1.0R v)), v);
}

/* Must fail: the steps are checked, not dropped. */
bool in_and_bad(int32_t x)
{
  return x > 0 && (_ghost_stmt(assert pure (Int32.v $(x) > 5)), true);
}

bool in_or_bad(int32_t x)
{
  return x > 0 || (_ghost_stmt(assert pure (Int32.v $(x) > 0)), true);
}

int32_t folded_bad(int32_t x)
{
  return (_ghost_stmt(assert pure (Int32.v $(x) > 5)), 1) ? x : 0;
}

/* A use of an alias behind a step is checked like any other: it holds
 * here, and must fail after `swap`. */
struct slab { uint32_t seq; uint32_t state; };
struct holder { struct slab *s; };

void swap(struct holder *a, struct holder *b);

uint32_t alias_use(struct holder *h, int32_t x)
  _requires(x > 0)
  _ensures(_inline_pulse(G.token $(x)))
{
  uint32_t *q = &h->s->seq;
  h->s->seq = 7;
  uint32_t v = (_ghost_stmt(G.mint $(x)), *q);
  _assert(v == 7);
  return v;
}

uint32_t alias_use_bad(struct holder *h, struct holder *g, int32_t x)
  _requires(x > 0)
  _ensures(_inline_pulse(G.token $(x)))
{
  uint32_t *q = &h->s->seq;
  swap(h, g);
  h->s->seq = 7;
  uint32_t v = (_ghost_stmt(G.mint $(x)), *q);
  _assert(v == 7);
  return v;
}

/* Must fail: a step in an alias's place runs at the declaration, as in C. */
struct box { int32_t v[4]; };

int32_t alias_place_bad(struct box *b)
{
  int32_t x = 0;
  int32_t *q = &b->v[(_ghost_stmt(assert pure (Int32.v $(x) == 1)), 0)];
  x = 1;
  *q = 5;
  return x;
}

/* Must fail: the step names the second `i`, not the first. */
int32_t scoped_bad(void)
{
  {
    int32_t i = 2;
    (void)i;
  }
  int32_t i = 1;
  return (_ghost_stmt(assert pure (Int32.v $(i) == 2)), i);
}

/* Must fail: the step names this file's `pn`, not ghost_in_expr_other.c's. */
static const int32_t pn = 1;

int32_t static_bad(void)
{
  return (_ghost_stmt(assert pure (Int32.v $(pn) == 2)), pn);
}

/* Must fail: a compound literal after a step or `_assert` in a comma is not
 * evaluated ahead of it. */
void use(int32_t *q);

void step_not_lone_bad(void)
{
  int32_t x = 0;
  (void)0, _ghost_stmt(assert pure (Int32.v $(x) == 1)), use(&(int32_t){ x = 1 });
}

void assert_left_bad(void)
{
  int32_t x = 0;
  _assert(x == 1), use(&(int32_t){ x = 1 });
}
