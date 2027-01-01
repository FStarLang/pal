#include "pal.h"
#include <stdint.h>

/* #726: a function with no body and no contract may write an object through
   any pointer it can find in what it is passed, and its generated
   specification does not say so. Each of these calls is refused. */

struct op;
struct ctx { void *p; };
union any { void *p; int32_t i; };
struct outer { const struct ctx *c; };
struct num { uintptr_t x; };
struct list { struct list *next; union any v[2]; };

void by_struct(struct ctx *c);
void by_value(struct ctx c);
void by_union(union any u);
void by_pointer(void **p);
void by_const_pointer(void *const *p);
void by_outer(const struct outer *o);
void by_list(struct list *l);
void by_op(struct op *o);
void by_number(uintptr_t x);
void by_num(struct num *n);

void at_struct(void) { int32_t a = 1; struct ctx c = {&a}; by_struct(&c); _assert(a == 1); }
void at_value(void) { int32_t a = 1; struct ctx c = {&a}; by_value(c); _assert(a == 1); }
void at_union(void) { int32_t a = 1; union any u; u.p = &a; by_union(u); _assert(a == 1); }
void at_pointer(void) { int32_t a = 1; void *p = &a; by_pointer(&p); _assert(a == 1); }
void at_const_pointer(void) { int32_t a = 1; void *p = &a; by_const_pointer(&p); _assert(a == 1); }
void at_outer(const struct outer *o) { by_outer(o); }
void at_list(_plain struct list *l) { by_list(l); }

void at_op(void) { int32_t a = 1; by_op((struct op *)&a); _assert(a == 1); }
void at_op_local(void) { int32_t a = 1; void *p = &a; struct op *o = p; by_op(o); _assert(a == 1); }
void at_number(void) { int32_t a = 1; by_number((uintptr_t)&a | 1); _assert(a == 1); }
void at_num(void) { int32_t a = 1; struct num n = {(uintptr_t)&a}; by_num(&n); _assert(a == 1); }

void at_number_later(void)
{
    int32_t a = 1;
    uintptr_t x = 0;
    x = (uintptr_t)&a;
    x += 1;
    by_number(x - 1);
    _assert(a == 1);
}

/* These know no object themselves; their callers are refused. */
void forward_number(uintptr_t x) { by_number(x + 1); }
void forward_twice(uintptr_t x) _ensures(1 == 1) { forward_number(x); }
void at_forward(void) { int32_t a = 1; forward_twice((uintptr_t)&a); _assert(a == 1); }

/* The object is the caller's, who is not told of the write. */
void at_void(_plain void *p) { by_op(p); }
void at_param(int32_t *p) _ensures(*p == _old(*p)) { by_number((uintptr_t)p); }
