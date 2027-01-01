#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* #732: what a definition states about a type itself is compared with what
   its declarations state, since clang only copies an annotation to a
   declaration that has none of its kind. */

_refine(this < 3) uint32_t late_ret(uint32_t x)
{
    return 7;
}
_refine(this < 9) uint32_t late_ret(uint32_t x);

_refine(this < 3) uint32_t early_ret(uint32_t x);
_refine(this < 9) uint32_t early_ret(uint32_t x)
{
    return 7;
}

/* Also beside a `_requires` that they agree on. */
_refine(this < 3) uint32_t with_req(uint32_t x) _requires(x == 1)
{
    return 7;
}
_refine(this < 9) uint32_t with_req(uint32_t x) _requires(x == 1);

uint32_t late_param(_refine(this < 3) uint32_t x)
{
    return x;
}
uint32_t late_param(_refine(this < 9) uint32_t x);

uint32_t early_param(_refine(this < 9) uint32_t x);
uint32_t early_param(_refine(this < 3) uint32_t x)
{
    return x;
}

typedef _refine(this < 3) uint32_t under3;
typedef _refine(this < 9) uint32_t under9;

under3 through_typedef(void)
{
    return 2;
}
under9 through_typedef(void);

under3 early_typedef(void);
under9 early_typedef(void)
{
    return 2;
}

void mode(_out uint32_t *p)
{
    *p = 1;
}
void mode(_consumes uint32_t *p);

void other_param(const uint32_t *x, const uint32_t *y, _refine(*this == *x) uint32_t *z);
void other_param(const uint32_t *p, const uint32_t *q, _refine(*this == *q) uint32_t *r) { }
