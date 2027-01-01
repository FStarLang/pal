// Test: a pointer rebuilt from an integer that holds a pointer's address
// (#641). `(T *)((uintptr_t)p + k)`, with `k` a constant, is the `T` that is
// `k` bytes into what `p` points at: `p` itself, an element `p + n`, or a
// field or array-field element nested in one. The `_bad` functions are false
// in C and must fail (expected-verification-failures.txt); `second_bad` used
// to verify, reading the element `sizeof(int)` elements rather than bytes
// from the start of the array. Alignment masks are not followed
// (ptr_int_offset_refused).

#include "ptr_int_offset.h"

/* The three shapes of the issue. */
int zero(int *p)
    _requires(*p == 1)
    _ensures(return == 1)
{
    return *(int *)((uintptr_t)p + 0);
}

int field_b(struct pair *s)
    _requires(s->b == 1)
    _ensures(return == 1)
{
    return *(int32_t *)((uintptr_t)s + offsetof(struct pair, b));
}

int field_b_bad(struct pair *s)
    _requires(s->a == 2 && s->b == 1)
    _ensures(return == 2)
{
    return *(int32_t *)((uintptr_t)s + offsetof(struct pair, b));
}

int second(_array int *a)
    _requires(a._length == 2 && a[1] == 1)
    _ensures(return == 1)
{
    return *(int *)((uintptr_t)a + sizeof(int));
}

/* `sizeof(int)` bytes on is a[1], not a[4]. */
int second_bad(_array int *a)
    _requires(a._length == 8 && a[4] == 7)
    _ensures(return == 7)
{
    return *(int *)((uintptr_t)a + sizeof(int));
}

int past_end_bad(_array int *a)
    _requires(a._length == 2)
{
    return *(int *)((uintptr_t)a + 2 * sizeof(int));
}

/* `p` owns one int, and the next one is not its. */
int one_past_bad(int *p)
    _requires(*p == 1)
{
    return *(int *)((uintptr_t)p + sizeof(int));
}

/* A store, through a macro and with the integer on the right of `+`. */
void write_b(struct pair *s)
    _requires(s->a == 1)
    _ensures(s->a == 1 && s->b == 5)
{
    *AT(int32_t, s, offsetof(struct pair, b)) = 5;
}

void write_b_bad(struct pair *s)
    _ensures(s->a == 5)
{
    *(int32_t *)(offsetof(struct pair, b) + (uintptr_t)s) = 5;
}

/* An offset reached by subtracting. */
int sub_offset(struct pair *s)
    _requires(s->b == 6)
    _ensures(return == 6)
{
    return *(int32_t *)((uintptr_t)s + sizeof(struct pair) - sizeof(int32_t));
}

int sub_offset_bad(struct pair *s)
    _requires(s->a == 6 && s->b == 7)
    _ensures(return == 6)
{
    return *(int32_t *)((uintptr_t)s + sizeof(struct pair) - sizeof(int32_t));
}

/* A field nested in a field, and an element of an array field. */
int nested(struct nest *n)
    _requires(n->in.b == 3)
    _ensures(return == 3)
{
    return *AT(int32_t, n, offsetof(struct nest, in.b));
}

int arr_field(struct nest *n)
    _requires(n->arr[2] == 4)
    _ensures(return == 4)
{
    return *AT(int32_t, n, offsetof(struct nest, arr) + 2 * sizeof(int32_t));
}

int arr_field_bad(struct nest *n)
    _requires(n->arr[1] == 4 && n->arr[2] == 5)
    _ensures(return == 4)
{
    return *AT(int32_t, n, offsetof(struct nest, arr) + 2 * sizeof(int32_t));
}

/* A struct-typed result, kept in a local, through a typedef. */
int inner_struct(struct nest *n)
    _requires(n->in.b == 6)
    _ensures(return == 6)
{
    pair_t *in = AT(pair_t, n, offsetof(struct nest, in));
    return in->b;
}

/* A field of an element of an array of structs. */
int struct_elems(_array struct pair *s)
    _requires(s._length == 2 && s[1].b == 8)
    _ensures(return == 8)
{
    return *AT(int32_t, s, sizeof(struct pair) + offsetof(struct pair, b));
}

int struct_elems_bad(_array struct pair *s)
    _requires(s._length == 2 && s[0].b == 8 && s[1].b == 9)
    _ensures(return == 8)
{
    return *AT(int32_t, s, sizeof(struct pair) + offsetof(struct pair, b));
}

/* Through `const void *`, into a `const` pointer local. */
int via_void_const(struct pair *s)
    _requires(s->b == 2)
    _ensures(return == 2)
{
    const int32_t *q =
        (const int32_t *)((uintptr_t)(const void *)s + offsetof(struct pair, b));
    return *q;
}

/* Through `void *` to the type read: `in.a`, not `in`. */
int via_void_struct(struct nest *n)
    _requires(n->in.a == 3 && n->in.b == 4)
    _ensures(return == 3)
{
    return *(int32_t *)(void *)((uintptr_t)n + offsetof(struct nest, in));
}

int via_void_struct_bad(struct nest *n)
    _requires(n->in.a == 3 && n->in.b == 4)
    _ensures(return == 4)
{
    return *(int32_t *)(void *)((uintptr_t)n + offsetof(struct nest, in));
}

/* A pointer field, read as a pointer. */
_plain int32_t *ptr_field(struct holder *h)
    _ensures(return == h->p)
{
    return *AT(int32_t *, h, offsetof(struct holder, p));
}

/* The pointer C gives, so a contract can say where it is. */
_plain int32_t *ret_offset(struct pair *s)
    _ensures(return == &s->b)
{
    return AT(int32_t, s, offsetof(struct pair, b));
}

_plain int32_t *ret_offset_bad(struct pair *s)
    _ensures(return == &s->a)
{
    return AT(int32_t, s, offsetof(struct pair, b));
}

/* For `void *`, the outermost object at that address. */
_plain void *ret_void(struct pair *s)
    _ensures(return == (void *)&s->b)
{
    return (void *)((uintptr_t)s + offsetof(struct pair, b));
}

_plain void *ret_void_bad(struct pair *s)
    _ensures(return == (void *)s)
{
    return (void *)((uintptr_t)s + offsetof(struct pair, b));
}

/* A byte in the middle of an int is no object, but the pointer may still be
   formed. */
_plain unsigned char *ret_byte(int32_t *p)
{
    return (unsigned char *)((uintptr_t)p + 1);
}

/* Lent to a callee. */
void call_offset(struct pair *s)
    _requires(s->a == 1)
    _ensures(s->a == 1 && s->b == 3)
{
    set3(AT(int32_t, s, offsetof(struct pair, b)));
}

/* Reads in `?:` and `&&`, after an early return. */
int in_cond(struct pair *s, int c)
    _requires(s->a == 1 && s->b == 2)
    _ensures(return == (c ? 2 : 1))
{
    return c ? *AT(int32_t, s, offsetof(struct pair, b)) : s->a;
}

int in_and(struct pair *s)
    _requires(s->a == 1 && s->b == 2)
    _ensures(return == 1)
{
    if (s->a != 1)
        return 0;
    return s->a == 1 && *AT(int32_t, s, offsetof(struct pair, b)) == 2;
}

int in_and_bad(struct pair *s)
    _requires(s->a == 1 && s->b == 3)
    _ensures(return == 1)
{
    return s->a == 1 && *AT(int32_t, s, offsetof(struct pair, b)) == 2;
}

/* A mask is not followed where nothing is read either: `&*e` is `e`, the
   invalid pointer, not `p`. */
_plain int32_t *mask_addr_bad(int32_t *p)
    _ensures(return == p)
{
    return &*(int32_t *)((uintptr_t)p & ~(uintptr_t)3);
}
