#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include "proto.h"
#include "inl.h"

/* #607: a prototype after the definition keeps the definition's contract,
   which this body breaks (expected to fail). */
int answer(void) _ensures(return == 1)
{
    return 2;
}

int answer(void);

/* #607: annotated types on a prototype after the definition are the
   function's, and this body breaks them (expected to fail), whichever of the
   two files that include late.h comes first: the inputs are translated in
   sorted order, and set8 is defined in the second. */
void set7(_out uint32_t *p)
{
    *p = 8;
}

/* The same through a linker alias: a later plain prototype of the aliased
   function does not erase the refinement it adopts from the alias's contract
   (expected to fail). */
#define weak_alias(old, new) \
    extern __typeof(old) new __attribute__((__weak__, __alias__(#old)))

void aset(_out _refine(*this == 7) uint32_t *p) _ensures(1 == 1);
void __aset(_out uint32_t *p);

void __aset(_out uint32_t *p)
{
    *p = 8;
}

weak_alias(__aset, aset);

void __aset(_out uint32_t *p);

/* An annotation lent through a typedef counts: through an alias's contract
   (expected to fail), through a later prototype (expected to fail; a file
   translated separately would rely on it), and for `_array` (verifies). */
_refine(this < 10) typedef uint32_t small;
typedef _array const uint8_t *bytes;

void sets(_out small *p) _ensures(1 == 1);

void __sets(_out uint32_t *p)
{
    *p = 50;
}

weak_alias(__sets, sets);

void ts(_out uint32_t *p)
{
    *p = 50;
}

void ts(_out small *p);

uint8_t second(bytes a) _requires(a._length >= 2) _ensures(return == a[1]);

uint8_t __second(const uint8_t *a)
{
    return a[1];
}

weak_alias(__second, second);

/* An alias's contract and a later prototype lend different parameters, both
   of which bind the definition (verifies). */
void fill(_array uint8_t *a, _out uint32_t *n) _requires(a._length >= 1) _ensures(1 == 1);

void __fill(uint8_t *a, _out uint32_t *n)
{
    a[0] = 1;
    *n = 7;
}

weak_alias(__fill, fill);

void __fill(uint8_t *a, _out _refine(*this == 7) uint32_t *n);

/* The same for inline definitions in a shared header: other.c's refinement
   binds them whatever the order of the files that redeclare them, plainly,
   before and after it (expected to fail). */
extern void inl_x(_out uint32_t *p);
inline void inl_y(_out uint32_t *p);

/* A prototype after the definition may spell its types differently, and so
   may one before it that the definition is still checked against. */
size_t id_s(size_t x) _ensures(return == x)
{
    return x;
}

unsigned long id_s(unsigned long x);

unsigned long id_u(unsigned long x) _ensures(return == x);

size_t id_u(size_t x) _ensures(return == x)
{
    return x;
}

unsigned long id_u(unsigned long x);

/* A refined result on a prototype after the definition binds the body: rg
   verifies and rg_bad is expected to fail. */
uint32_t rg(void) _ensures(return >= 1)
{
    return 5;
}

_refine(this < 10) uint32_t rg(void);

uint32_t rg_use(void) _ensures(return < 10)
{
    return rg();
}

uint32_t rg_bad(void) _ensures(return >= 1)
{
    return 50;
}

_refine(this < 10) uint32_t rg_bad(void);

/* `_pure`, restated after the definition, as by a header included before and
   after it, is kept: use_sq relies on it. */
_pure uint32_t sq(uint32_t x) _requires(x < 100) _ensures(return == x * x);

uint32_t sq(uint32_t x) _requires(x < 100) _ensures(return == x * x)
{
    return x * x;
}

_pure uint32_t sq(uint32_t x) _requires(x < 100) _ensures(return == x * x);

uint32_t use_sq(void) _ensures(return == sq(3))
{
    return sq(3);
}

/* #636: a contract on the definition when the prototype has none. */
uint32_t next(uint32_t x)
    _requires(x < 100)
    _ensures(return == x + 1)
{
    return x + 1;
}

uint32_t two(void) _ensures(return == 2)
{
    return next(1);
}

/* #637: the same contract, spelled differently on the declaration and the
   definition. */
typedef uint32_t u32;

int check(_nullable const int *p)
    _ensures(p == NULL ==> return == 0)
    _ensures(p != NULL ==> return == 1);
u32 inc(u32 n) _requires(n < (u32)100) _ensures(return == n + 1);
u32 width(u32 n) _requires(n <= sizeof(u32)) _ensures(return == n);

int check(_nullable const int *p)
    _ensures(p == 0 ==> return == 0)
    _ensures(p != 0 ==> return == 1)
{
    return p == NULL ? 0 : 1;
}

u32 inc(u32 n) _requires(n < (uint32_t)100) _ensures(return == n + 1)
{
    return n + 1;
}

u32 width(u32 n) _requires(n <= sizeof(uint32_t)) _ensures(return == n)
{
    return n;
}

#include "late.h"
