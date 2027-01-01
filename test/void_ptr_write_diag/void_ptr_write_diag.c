#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* #702: a function with no body and no contract may write through a
   `void *`, but its generated specification cannot say so. The call is
   refused, as is a `memcpy` whose effect PAL does not translate. */

struct pair { uint8_t a[4]; uint8_t b[4]; };

void fill(void *d);
static void (*const FILL)(void *d) = fill;

void at_local(void)
{
    uint32_t a = 1;
    fill(&a);
    _assert(a == 1);
}

void at_element(void)
{
    uint32_t a[4] = {1, 2, 3, 4};
    fill(&a[1]);
    _assert(a[1] == 2);
}

void at_field(struct pair *p) { fill(p->b); }

/* A caller of this would not know that `*d` was written. */
void forwarded(void *d) { fill(d); }

void at_pointer(int32_t c)
{
    uint32_t a = 1;
    if (c) FILL(&a);
    _assert(a == 1);
}

void copy_other_type(void)
{
    uint32_t a = 1;
    int32_t b = 2;
    memcpy(&a, &b, sizeof(a));
}

void copy_part(void)
{
    uint32_t a = 1, b = 2;
    memcpy(&a, &b, 2);
}

void copy_middle(void)
{
    uint8_t a[4] = {1, 2, 3, 4};
    memmove(a, &a[1], 3);
}

void copy_same_object(struct pair *p) { memcpy(p->a, p->b, 4); }

void copy_odd_size(_array uint32_t *d, _array const uint32_t *s, size_t n)
    _requires(d._length == n && s._length == n)
{
    memcpy(d, s, n);
}

void copy_alias(void)
{
    uint8_t a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8};
    uint8_t *p = a;
    memcpy(p, b, 4);
    _assert(a[0] == 1);
}
