#include "pal.h"
#include <stddef.h>
#include <stdint.h>

// #628, #629: a null test inside `&&` / `||` settles the arm (and the right
// operand) that runs only where the pointer is not null.

struct S { int32_t a; int32_t b; };
struct T { struct S s; int32_t n; };

int32_t and_then(_nullable struct S *p)
{
  if (p != NULL && p->a > 0) {
    return p->b;
  }
  return 0;
}

int32_t or_return(_nullable struct S *p)
{
  if (p == NULL || p->a <= 0) {
    return 0;
  }
  return p->b;
}

void chain_write(_nullable struct S *p)
{
  if (p && p->a > 0 && p->b > 0) {
    p->a = p->b;
  }
}

// `p == NULL && ...` settles nothing about `p` in either arm.
int32_t null_and(_nullable struct S *p, int32_t x)
{
  if (p == NULL && x > 0) {
    return 0;
  }
  return 1;
}

/* returns the address of `t->s`, or NULL */
struct S *find(struct T *t)
  _ensures(return == NULL || return == &t->s);

int32_t alias_and(struct T *t)
{
  struct S *q = find(t);
  if (q != NULL && q->a > 0) {
    return q->b;
  }
  return 0;
}

int32_t alias_or(struct T *t)
{
  struct S *q = find(t);
  if (q == NULL || q->a <= 0) {
    return 0;
  }
  return q->b;
}

// Must fail: `q->a` is read where `q` is NULL.
int32_t alias_or_bad(struct T *t)
{
  struct S *q = find(t);
  if (q != NULL || q->a > 0) {
    return 1;
  }
  return 0;
}

int32_t alias_and_bad(struct T *t)
{
  struct S *q = find(t);
  if (q == NULL && q->a > 0) {
    return 1;
  }
  return 0;
}

// Must fail: the left operand tests `v`, not `q`, and reads `q->a`.
int32_t alias_assign_bad(struct T *t, int32_t x)
{
  struct S *q = find(t);
  int32_t v;
  if ((v = q->a) == 0 || x > 0) {
    return 1;
  }
  return v;
}
