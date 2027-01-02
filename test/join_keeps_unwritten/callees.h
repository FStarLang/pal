#pragma once
#include "pal.h"
#include <stdint.h>

/* Functions the tests call; callees.c defines all but the externals. */

struct N { int32_t v; int32_t *q; };
typedef int32_t *iptr;

/* Externals, with no body. Each has a contract, so that what its calls may
   change does not depend on how PAL reads a missing one: `touch` is handed
   nothing, and `wr` leaves `*d` at a value it does not state. */
void touch(void) _ensures(1);
void wr(int32_t *d) _ensures(1);

int32_t id(int32_t x)
    _ensures(return == x);

void set9(int32_t *q)
    _ensures(*q == 9);

int32_t set9_ret(int32_t *q)
    _ensures(*q == 9 && return == 1);

int32_t neg(int32_t a)
    _requires(a > -100 && a < 100)
    _ensures(return == -a);

void put9(int32_t *q)
    _ensures(*q == 9);

int32_t plain0(_plain int32_t *q)
    _ensures(return == 0);
