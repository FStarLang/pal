/* A call to a function with neither a body nor a contract is refused when C
 * lets the function write memory the contract assumed from its type does not
 * own (extern_callee_reach_diag). It is not refused when all such memory is
 * `const`, when a refinement states its ownership, when the function says
 * what it does (a contract, a `_refine`, `_pure`), for `NULL`, or for a body
 * that keeps the pointer it is given (#608). The `_bad` functions must fail
 * (expected-verification-failures.txt). */

#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct NFC { _nullable const int32_t *maybe; int32_t n; };
struct CRC { _core_ref const int32_t *back; int32_t n; };
struct LC { const struct LC *next; int32_t v; };
struct UC { union { const int32_t *p; int64_t l; } u; int32_t n; };
struct ARC { const int32_t *ps[2]; int32_t n; };
struct P2 { int32_t a; int32_t b; };

void pp(int32_t **p);
void pcp(const int32_t **p);          /* may point `*p` elsewhere */
void cpcp(const int32_t *const *p);
void nfc(const struct NFC *s);
void crc(struct CRC *s);
void lc(struct LC *l);
void uc(struct UC *u);
void arc(struct ARC *a);
void plain_c(_plain const int32_t *p);
void core_c(_core_ref const int32_t *p);
void arrayptr_c(_arrayptr const int32_t *p);
void plain_owned(_plain _refine((_slprop) _inline_pulse(
    exists* v. int32_t_pts_to $(this) 1.0R v)) int32_t *p);
typedef _plain int32_t *owned_int _refine((_slprop) _inline_pulse(
    exists* v. int32_t_pts_to $(this) 1.0R v));
void take_owned(owned_int p);
_pure int32_t peek_pp(int32_t **p);   /* `_pure`: nothing is written */
void with_contract(int32_t **p) _ensures(true);
void refined(int32_t *p _refine(*this >= 0), int32_t **pp);
void one(int32_t *p);                 /* e.g. { p[1] = 0; } */
void from(_array int32_t *a);         /* e.g. { a[1] = 0; } */
void core_w(_core_ref int32_t *p);    /* e.g. { if (p) *p = 0; } */
void settle(int32_t *p) _ensures(true);
void look(const int32_t *p);

int32_t to_const(void)
    _ensures(return == 1)
{
    int32_t x = 1;
    const int32_t *q = &x;
    pcp(&q);
    cpcp(&q);
    return x;
}

int32_t const_fields(void)
    _ensures(return == 1)
{
    int32_t x = 1;
    struct NFC a;
    a.maybe = &x;
    a.n = 0;
    nfc(&a);
    struct CRC b;
    b.back = &x;
    b.n = 0;
    crc(&b);
    struct LC c;
    c.next = 0;
    c.v = 0;
    struct LC d;
    d.next = &c;
    d.v = 1;
    lc(&d);
    return x + c.v;
}

void const_members(struct UC *e, struct ARC *f)
{
    uc(e);
    arc(f);
}

/* Pointers to `const` the contract owns nothing behind. */
int32_t annotated_const(void)
    _ensures(return == 1)
{
    int32_t x = 1;
    plain_c(&x);
    core_c(&x);
    arrayptr_c(&x);
    return x;
}

/* A refinement states what a `_plain` pointer owns, and it comes back at a
   new value. */
int32_t plain_owned_ok(void)
    _ensures(return == 2)
{
    int32_t x = 1;
    plain_owned(&x);
    x = 2;
    return x;
}

int32_t plain_owned_bad(void)
    _ensures(return == 1)
{
    int32_t x = 1;
    plain_owned(&x);
    return x;
}

/* So does the refinement of a pointer typedef, which the function shares
   with others and so does not say what it does itself. */
int32_t typedef_owned_ok(void)
    _ensures(return == 2)
{
    int32_t x = 1;
    take_owned(&x);
    x = 2;
    return x;
}

/* What the function says of itself. */
void annotated(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    int32_t y = peek_pp(&p);
    with_contract(&p);
    refined(&x, &p);
}

/* Around the object handed over there is nothing else, or nothing the callee
   may reach (a member other than the first, or the rest of an array handed
   over whole as an `_array`). */
int32_t around_ok(void)
    _ensures(return == 1)
{
    int32_t a[1] = {1};
    one(&a[0]);
    int32_t b[2] = {1, 1};
    from(&b[0]);
    from(b);
    struct P2 s;
    s.a = 1;
    s.b = 1;
    one(&s.b);
    return s.a;
}

/* A body that only reads through the pointer it is given, compares it, or
   passes it to a function with a contract or as a pointer to `const` keeps
   it, so it may be given an element of an array. */
int32_t keep(int32_t *q)
{
    int32_t none = q == 0;
    int32_t v = *q;
    settle(q);
    look(q);
    if (none)
        return 0;
    return v;
}

int32_t kept_ok(void)
    _ensures(return == 1)
{
    int32_t b[2] = {1, 1};
    int32_t r = keep(&b[0]);
    return b[1];
}

/* Nothing is reached through `NULL`. */
int32_t null_arg(void)
    _ensures(return == 1)
{
    int32_t x = 1;
    core_w(NULL);
    return x;
}

/* Through a function pointer, the generated contract cannot be met. */
int32_t via_bad(void (*f)(int32_t **) _refine((_slprop) _inline_pulse(
                    is_valid $(this) true (pre_of Funcptr_pp.func_pp__fp)
                        (post_of Funcptr_pp.func_pp__fp))))
    _ensures(return == 1)
{
    int32_t x = 1;
    int32_t *p = &x;
    f(&p);
    return x;
}

void pass_pp(void)
{
    via_bad(pp);
}
