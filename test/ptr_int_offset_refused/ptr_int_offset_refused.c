// Test: a dereference of a pointer rebuilt from an integer that PAL cannot
// place in an object is refused, and the message says so (#641): an offset
// that is not that of an object of the type read or that lands in a field a
// packed layout or a typedef leaves unaligned, a variable offset, arithmetic
// in a signed or a narrower integer, an offset below the pointer, any
// alignment mask, a stored integer or pointer that may have changed, and the
// same in an `_assert`, which the front end does not see. After `free`, the
// message is about the freed block.

#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

struct pair { int32_t a; int32_t b; };
struct bits { int32_t x; uint32_t f : 4; };
struct flex { int32_t n; int32_t data[]; };
struct __attribute__((packed)) tight { char c; int32_t x; };
struct __attribute__((packed)) tight4 { char c[4]; int32_t x; };
typedef int32_t wide_int __attribute__((aligned(16)));
typedef int32_t __attribute__((aligned(1))) u32a1;
struct ua4 { char c[4]; u32a1 x; };
struct ua0 { u32a1 x; char c; };
typedef struct pair __attribute__((aligned(1))) pair1;
int32_t *global_ptr;

int misaligned_field(struct pair *s)
    _requires(s->a == 1 && s->b == 2)
{
    return *(int32_t *)((uintptr_t)s + 2);
}

/* `x` is at offset 1: `t->x` reads it, but `*(int32_t *)` at that address is
   undefined (C17 6.3.2.3p7). */
int32_t packed_offset(struct tight *t)
    _requires(t->x == 1)
{
    return *(int32_t *)((uintptr_t)t + 1);
}

/* `x`'s typedef lowers its alignment, and with it `struct ua4`'s: `s->x`
   may be misaligned for an `int32_t *`. */
int32_t ua4_offset(struct ua4 *s)
    _requires(s->x == 1)
{
    return *(int32_t *)((uintptr_t)s + 4);
}

/* A `pair1` may be anywhere, so `p->b` may be misaligned for an `int32_t *`. */
int32_t pair1_offset(pair1 *p)
    _requires(p->b == 1)
{
    return *(int32_t *)((uintptr_t)p + 4);
}

/* `b` is an int32_t, not a uint32_t, and a bit-field has no address. */
uint32_t other_type(struct pair *s)
    _requires(s->b == 2)
{
    return *(uint32_t *)((uintptr_t)s + offsetof(struct pair, b));
}

uint32_t bitfield(struct bits *s)
    _requires(s->x == 1)
{
    return *(uint32_t *)((uintptr_t)s + sizeof(int32_t));
}

/* A flexible array member, reached as if `f` were an array of structs. */
int32_t flex_data(struct flex *f)
    _requires(f->n == 1)
{
    return *(int32_t *)((uintptr_t)f + offsetof(struct flex, data));
}

int variable_offset(struct pair *s, size_t i)
    _requires(s->b == 2 && i == 4)
{
    return *(int32_t *)((uintptr_t)s + i);
}

/* Signed arithmetic, which may overflow, and a truncated address. */
int signed_offset(struct pair *s)
    _requires(s->b == 2)
{
    return *(int32_t *)((intptr_t)s + 4);
}

int narrow(struct pair *s)
    _requires(s->b == 2)
{
    return *(int32_t *)(uintptr_t)((uint32_t)(uintptr_t)s + 4);
}

/* Below the pointer, in the object that contains it. */
int below(struct pair *s)
    _requires(s->a == 1)
{
    return *(int32_t *)((uintptr_t)&s->b - 4);
}

/* An alignment mask keeps the address only if it is aligned, and nothing a
   function sees says so: C lets a declaration give an object less alignment
   than its type -- a typedef, or `aligned(1)` on the variable -- and its
   address is then a plain `struct pair *` or `int32_t *`. So no mask is
   followed: not one that clears bits the address already has clear (even
   where the contract says so), rounds up, follows an offset, is written
   through or is stored, and not through a round trip. */
int mask(int *p)
    _requires(*p == 1 && (uintptr_t)p % 4 == 0)
    _ensures(return == 1)
{
    return *(int *)((uintptr_t)p & ~(uintptr_t)3);
}

void mask_write(int32_t *p)
    _ensures(*p == 2)
{
    *(int32_t *)((uintptr_t)p & ~(uintptr_t)3) = 2;
}

int64_t align_up(int64_t *p)
    _requires(*p == 5)
    _ensures(return == 5)
{
    return *(int64_t *)(((uintptr_t)p + 7) & ~(uintptr_t)7);
}

int mask_field(struct pair *s)
    _requires(s->b == 4)
    _ensures(return == 4)
{
    return *(int32_t *)(((uintptr_t)s + offsetof(struct pair, b)) &
                        ~(uintptr_t)3);
}

int mask_stored(int32_t *p)
    _requires(*p == 7)
    _ensures(return == 7)
{
    uintptr_t m = (uintptr_t)p & ~(uintptr_t)3;
    return *(int32_t *)m;
}

/* A caller may pass `&v` with `pair1 v;` or
   `struct pair v __attribute__((aligned(1)));` at an odd address, and then
   `(p & ~3) + 4` is not `&p->b` but straddles `v.a` and `v.b`. */
int32_t sp_mask(struct pair *p)
    _requires(p->b == 1)
    _ensures(return == 1)
{
    return *(int32_t *)(((uintptr_t)p & ~(uintptr_t)3) + 4);
}

int32_t rt_mask_bad(pair1 *p)
    _requires(p->b == 1)
    _ensures(return == 1)
{
    return *(int32_t *)(
        (((uintptr_t)(struct pair *)(uintptr_t)p) & ~(uintptr_t)3) + 4);
}

/* Masks that may clear bits of the address: wider than an int32_t's
   alignment, wider than an int32_t's even when a typedef asks for more, and
   on a struct. */
int wide_mask(int32_t *p)
    _requires(*p == 1 && (uintptr_t)p % 8 == 0)
{
    return *(int32_t *)((uintptr_t)p & ~(uintptr_t)7);
}

int typedef_mask(wide_int *p)
    _requires(*p == 1)
{
    return *(wide_int *)((uintptr_t)p & ~(uintptr_t)15);
}

int struct_mask(struct pair *s)
    _requires(s->a == 1)
{
    return (*(struct pair *)((uintptr_t)s & ~(uintptr_t)3)).a;
}

/* Reads that say nothing of the alignment of the masked pointer: of a
   field a packed layout, or a typedef that lowers its alignment, leaves
   unaligned, and through a pointer that need not be aligned because it is
   not a parameter or is changed. */
int32_t packed_field_mask(struct tight4 *t)
    _requires(t->x == 1)
{
    return *(int32_t *)(((uintptr_t)t & ~(uintptr_t)3) + 4);
}

int32_t ua4_mask_bad(struct ua4 *s)
    _requires(s->x == 1)
    _ensures(return == 1)
{
    return *(int32_t *)(((uintptr_t)s & ~(uintptr_t)3) + 4);
}

int32_t ua0_mask_bad(struct ua0 *s)
    _requires(s->x == 1)
    _ensures(return == 1)
{
    return *(int32_t *)((uintptr_t)s & ~(uintptr_t)3);
}

/* The pointee's typedef lowers its alignment, so a read through `p` says
   nothing of `p & ~3`. */
int32_t pair1_mask_bad(pair1 *p)
    _requires(p->b == 1)
    _ensures(return == 1)
{
    return *(int32_t *)(((uintptr_t)p & ~(uintptr_t)3) + 4);
}

int32_t u32a1_mask_bad(u32a1 *p)
    _requires(*p == 1)
    _ensures(return == 1)
{
    return *(int32_t *)((uintptr_t)p & ~(uintptr_t)3);
}

int32_t local_mask(struct tight *t)
    _requires(t->x == 1)
{
    int32_t *q = &t->x;
    return *(int32_t *)((uintptr_t)q & ~(uintptr_t)3);
}

int32_t changed_mask(int32_t *p, struct tight *t)
    _requires(*p == 1 && t->x == 1)
{
    p = &t->x;
    return *(int32_t *)((uintptr_t)p & ~(uintptr_t)3);
}

/* A stored integer that changes, that may be changed through its address,
   whose pointer changes, or whose initialisation a jump may skip: to a `case`
   after the declaration, or to a label after it. */
int stored_changed(struct pair *s)
    _requires(s->b == 2)
{
    uintptr_t n = (uintptr_t)s;
    n++;
    return *(int32_t *)n;
}

int stored_volatile(struct pair *s)
    _requires(s->a == 1)
{
    volatile uintptr_t n = (uintptr_t)s;
    return *(int32_t *)n;
}

int stored_addressed(struct pair *s)
    _requires(s->a == 1)
{
    uintptr_t n = (uintptr_t)s;
    uintptr_t *pn = &n;
    *pn = 0;
    return *(int32_t *)n;
}

int stored_ptr_changed(int32_t *p, int32_t *q)
    _requires(*p == 1 && *q == 2)
{
    uintptr_t n = (uintptr_t)p;
    p = q;
    return *(int32_t *)n;
}

int stored_ptr_addressed(int32_t *p, int32_t *q)
    _requires(*p == 1 && *q == 2)
{
    uintptr_t n = (uintptr_t)p;
    int32_t **pp = &p;
    *pp = q;
    return *(int32_t *)n;
}

int stored_volatile_ptr(int32_t *volatile p)
    _requires(*p == 1)
{
    uintptr_t n = (uintptr_t)p;
    return *(int32_t *)n;
}

/* A call may change a global. */
int stored_global(void)
{
    uintptr_t n = (uintptr_t)global_ptr;
    return *(int32_t *)n;
}

int stored_case(int32_t *p, int k)
    _requires(*p == 1)
    _ensures(return == 1)
{
    switch (k) {
    case 0:
        uintptr_t n = (uintptr_t)p;
    case 1:
        return *(int32_t *)n;
    }
    return 1;
}

int stored_goto(int32_t *p, int k)
    _requires(*p == 1)
    _ensures(return == 1)
{
    if (k)
        goto read;
    uintptr_t n = (uintptr_t)p;
read:
    return *(int32_t *)n;
}

/* An `_assert` is checked as written. */
void assert_offset(struct pair *s)
    _requires(s->a == 1 && s->b == 2)
{
    _assert(*(int32_t *)((uintptr_t)s + 4) == 2);
}

/* The block the integer points into is freed. */
int32_t freed_offset(void)
{
    int32_t *b = calloc(4, sizeof(int32_t));
    if (!b)
        return 0;
    uintptr_t n = (uintptr_t)b + sizeof(int32_t);
    free(b);
    return *(int32_t *)n;
}
