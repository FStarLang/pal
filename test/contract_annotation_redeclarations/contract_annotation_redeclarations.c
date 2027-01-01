#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* #732: a definition and its declarations may state the same annotations,
   whatever they call the parameters and however they spell the types. */

typedef uint32_t u32;
typedef _refine(this < 9) uint32_t under9;

_refine(this < 9) uint32_t late(uint32_t x)
{
    return 7;
}
_refine(this < 9) uint32_t late(uint32_t y);

_refine(this < 9) u32 early(uint32_t lim, _refine(this <= lim) uint32_t x);
_refine(this < 9) uint32_t early(uint32_t max, _refine(this <= max) uint32_t x)
{
    return x < 9 ? x : 8;
}
_refine(this < 9) uint32_t early(u32 n, _refine(this <= n) u32 x);

under9 named(void) _ensures(return == 8)
{
    return 8;
}
_refine(this < 9) uint32_t named(void);

void set(_out uint32_t *p)
{
    *p = 1;
}
void set(_out uint32_t *q);

/* A plain declaration states nothing, and does not conflict. */
_refine(this < 9) uint32_t plain(_array uint32_t *p) _requires(p._length == 1)
{
    return p[0] < 9 ? p[0] : 0;
}
uint32_t plain(uint32_t *p);

/* A definition that states nothing takes the annotations of a later
   declaration. */
uint32_t lent(uint32_t x)
{
    return x;
}
uint32_t lent(_refine(this < 9) uint32_t x);

uint32_t lent_ret(void)
{
    return 8;
}
under9 lent_ret(void);

uint32_t use(void) _ensures(return < 9)
{
    uint32_t a = late(1);
    uint32_t b = early(3, 2);
    uint32_t c = named();
    lent(a);
    lent(b);
    lent(c);
    return lent_ret();
}

/* A typedef and a `_refine` written out can say the same. */
_refine(this < 9) uint32_t both(void);
under9 both(void)
{
    return 8;
}
under9 plain_later(void)
{
    return 8;
}
uint32_t plain_later(void);

uint32_t use_both(void) _ensures(return < 17)
{
    return both() + plain_later();
}

/* The definition may add to an earlier declaration, and a later one to it. */
uint32_t first(_array const uint32_t *p);
uint32_t first(_array _refine(this._length == 2) const uint32_t *p)
{
    return p[1];
}
void fill(_out uint32_t *p)
{
    *p = 7;
}
void fill(_out _refine(*this == 7) uint32_t *p);

uint32_t use_added(_array const uint32_t *p) _requires(p._length == 2)
{
    uint32_t v;
    fill(&v);
    _assert(v == 7);
    return first(p);
}

/* The parameters may be named the other way around. */
void swapped(uint32_t *a, _refine(*this == *a) uint32_t *b);
void swapped(uint32_t *b, uint32_t *a)
{
    *b = 1;
    *a = 1;
}

/* A later declaration may use names of its own. */
void renamed(const uint32_t *from, _refine(*this == *from) uint32_t *to) { }
void renamed(const uint32_t *p, uint32_t *q);
