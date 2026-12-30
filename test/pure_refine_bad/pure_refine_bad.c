// A call of a `_pure` function outside the `_refine` on its parameter. The
// contracts are false there, so each function would prove `false` if the
// refinement were not part of the `requires` (#665).

#include "pal.h"
#include <stdint.h>

typedef _refine(this < 100) uint32_t small_t;
struct _refine(this.n < 100) box { uint32_t n; };

_pure uint32_t succ(_refine(this < 100) uint32_t x) _ensures(return == x + 1);
_pure uint32_t succ_typedef(small_t x) _ensures(return == x + 1);
_pure uint32_t succ_plain(_plain _refine(this < 100) uint32_t x) _ensures(return == x + 1);
_pure uint32_t succ_box(struct box x) _ensures(return == x.n + 1);
_pal_admit _pure uint32_t succ_admitted(small_t x) _ensures(return == x + 1)
{
    return x + 1;
}
_pure uint32_t defined(small_t x) { return x + 1; }

// An ordinary function: the clause is written on the parameter, below `_plain`.
uint32_t succ_fn(_plain _refine(this < 100) uint32_t x) _ensures(return == x + 1);

void direct_bad(void)
{
    uint32_t r = succ(0xFFFFFFFFu);
    _assert(r > 0xFFFFFFFFu);
}

void spec_bad(uint32_t y)
{
    _assert(succ(y) == y + 1);
    _assert(y != 0xFFFFFFFFu);
}

void typedef_bad(void)
{
    uint32_t r = succ_typedef(0xFFFFFFFFu);
    _assert(r > 0xFFFFFFFFu);
}

void plain_bad(void)
{
    uint32_t r = succ_plain(0xFFFFFFFFu);
    _assert(r > 0xFFFFFFFFu);
}

void struct_bad(_plain struct box b) _requires(b.n == 0xFFFFFFFFu)
{
    uint32_t r = succ_box(b);
    _assert(r > 0xFFFFFFFFu);
}

void admitted_bad(void)
{
    uint32_t r = succ_admitted(0xFFFFFFFFu);
    _assert(r > 0xFFFFFFFFu);
}

void defined_bad(void)
{
    uint32_t r = defined(0xFFFFFFFFu);
}

void plain_fn_bad(void)
{
    uint32_t r = succ_fn(0xFFFFFFFFu);
    _assert(r > 0xFFFFFFFFu);
}

_pure small_t result_bad(uint32_t x) { return x; }
