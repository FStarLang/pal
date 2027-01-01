#include "pal.h"
#include <stdint.h>
#include "proto.h"

/* #636: a contract only on the definition is accepted, with a warning when
   a prototype is one other files see, even if another one is not. */
int fwd(int x);

int fwd(int x) _ensures(return == x)
{
    return x;
}

/* #607: a prototype after the definition with another contract. */
int answer(void) _ensures(return == 1)
{
    return 1;
}

int answer(void) _ensures(return == 2);

/* #607: a contract after a definition with none, which clang drops. */
int late(void)
{
    return 2;
}

int late(void) _ensures(return == 1);

/* #607: a marker after a definition that has a contract, which clang keeps
   but PAL would drop. */
int marked(void) _ensures(return == 1)
{
    return 1;
}

_pal_ignore int marked(void);

/* A plain prototype after the definition does not hide that an earlier one
   has different types. */
uint32_t np(_nullable uint32_t *p) _requires(1 == 1);
uint32_t np(_array uint32_t *p)
{
    return 0;
}

uint32_t np(uint32_t *p);

/* #607: a parameter mode on a prototype after the definition, when an
   earlier prototype states the contract. */
uint32_t rd(uint32_t *p) _ensures(return == 1);

uint32_t rd(uint32_t *p) _ensures(return == 1)
{
    uint32_t v = *p;
    *p = 1;
    return v - v + 1;
}

uint32_t rd(_out uint32_t *p);

/* #607: prototypes after the definition with conflicting modes. */
void cm(uint32_t *p)
{
    *p = 1;
}

void cm(_out uint32_t *p);
void cm(_consumes uint32_t *p);

/* #637: contracts that are not the same must still differ. */
typedef uint8_t u8;
typedef uint32_t u32;

u32 narrow(u32 n) _ensures(return == (u8)n);
u32 narrow(u32 n) _ensures(return == (u32)n)
{
    return n;
}

uint32_t m1(uint32_t x) _requires(x < 100);
uint32_t m1(uint32_t x) _requires(x <= 100)
{
    return x;
}

uint32_t m2(uint32_t x) _ensures(return == (uint8_t)x);
uint32_t m2(uint32_t x) _ensures(return == (uint8_t)(x + 1))
{
    return (uint8_t)(x + 1);
}

int32_t m3(int32_t x) _requires(x > -5) _ensures(return == -x);
int32_t m3(int32_t x) _requires(x > -5) _ensures(return == ~x)
{
    return ~x;
}

uint32_t m4(uint32_t x) _requires(x <= sizeof(uint8_t));
uint32_t m4(uint32_t x) _requires(x <= sizeof(uint64_t))
{
    return x;
}

uint32_t m5(uint32_t x) _ensures(return == 0);
uint32_t m5(uint32_t x) _ensures(return == 5)
{
    return 5;
}
