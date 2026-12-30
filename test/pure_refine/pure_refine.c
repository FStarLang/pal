// A `_refine` on a parameter of a `_pure` function is part of its `requires`,
// so the assumed contract of one without a body covers only the arguments the
// refinement admits (#665).

#include "pal.h"
#include <stdint.h>

typedef _refine(this < 100) uint32_t small_t;

struct _refine(this.lo <= this.hi) range { uint32_t lo; uint32_t hi; };
struct holder { struct range r; _refine(this < 100) uint32_t n; };

_pure uint32_t succ(_refine(this < 100) uint32_t x) _ensures(return == x + 1);
_pure uint32_t succ_typedef(small_t x) _ensures(return == x + 1);
_pure uint32_t succ_plain(_plain _refine(this < 100) uint32_t x) _ensures(return == x + 1);
_pure uint32_t len(struct range x) _ensures(return == x.hi - x.lo);
_pure uint32_t held(struct holder x) _ensures(return == x.n + 1);
// `_plain` takes the bare value, whatever its type says.
_pure uint32_t same(_plain small_t x) _ensures(return == x);

_pal_admit _pure uint32_t succ_admitted(small_t x) _ensures(return == x + 1)
{
    return x + 1;
}

// With a body, the refinement is what rules the signed overflow out.
_pure int32_t succ_signed(_refine(this < 100) int32_t x) _ensures(return == x + 1)
{
    return x + 1;
}

// The result satisfies its type's refinement.
_pure small_t opaque(uint32_t x);
_pure small_t clamp(uint32_t x)
{
    return x < 100 ? x : 0;
}

// A predicate the invariant is written with cannot require the invariant.
struct even;
_pure _Bool even_ok(struct even x);
struct _refine(even_ok(this)) even { uint32_t n; };
_pure _Bool even_ok(struct even x) { return x.n % 2 == 0; }

uint32_t half(struct even x) _ensures(return * 2 == x.n)
{
    return x.n / 2;
}

void calls(uint32_t y, struct range r, struct holder h) _requires(y < 100)
{
    uint32_t a = succ(y);
    uint32_t b = succ_typedef(y);
    uint32_t c = succ_admitted(y);
    uint32_t d = succ_plain(y);
    _assert(a == y + 1 && b == a && c == a && d == a);
    _assert(succ(y) == y + 1);
    uint32_t l = len(r);
    _assert(l <= r.hi);
    uint32_t n = held(h);
    _assert(n <= 100);
    uint32_t s = same(1000);
    _assert(s == 1000);
    uint32_t o = opaque(y);
    uint32_t e = succ(o);
    uint32_t k = clamp(y);
    uint32_t f = succ(k);
    int32_t g = succ_signed(-5);
    _assert(g == -4);
}

uint32_t checked(uint32_t x)
{
    return x < 100 ? succ(x) : 0;
}
