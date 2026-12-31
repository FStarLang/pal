#include <stdint.h>
#include "pal.h"

/* The validity of a function pointer made in a loop body or in an arm is put
   down where that scope ends, however it is left. */

int32_t id(int32_t x) _ensures(return == x) { return x; }
int32_t two(int32_t x) _ensures(return == 2) { return 2; }

struct ops { int32_t (*g)(int32_t); };

void loop(void)
{
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) {
        int32_t (*g)(int32_t) = id;
        int32_t r = g(1);
        _assert(r == 1);
        g = two;
        r = g(1);
        _assert(r == 2);
    }
}

void leaves(int c)
{
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) {
        int32_t (*g)(int32_t) = id;
        if (c) {
            int32_t (*h)(int32_t) = two;
            if (i == 1) break;
            if (i == 2) continue;
            h(2);
        }
        g(1);
    }
}

int32_t returns(void)
    _ensures(return == 0 || return == 1)
{
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) {
        int32_t (*g)(int32_t) = id;
        if (i == 1) return g(1);
    }
    return 0;
}

void nested(void)
{
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) {
        for (uint32_t j = 0; j < 3; j++) _invariant(j <= 3) {
            int32_t (*g)(int32_t) = id;
            if (j == 1) break;
            g(1);
        }
        int32_t (*h)(int32_t) = two;
        h(1);
    }
}

/* The outer pointer is still known after a loop that names the same target. */
void outer(void)
{
    int32_t (*g)(int32_t) = id;
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) {
        int32_t (*h)(int32_t) = id;
        h(1);
        if (i == 1) break;
    }
    int32_t r = g(2);
    _assert(r == 2);
}

void arms(int c)
{
    int32_t (*g)(int32_t);
    if (c) { g = id; } else { g = id; }
    int32_t r = g(4);
    _assert(r == 4);
    if (c) { g = id; } else { g = two; }
}

void cond(int c) { int32_t (*g)(int32_t) = c ? id : two; }

void switches(int c)
{
    int32_t (*g)(int32_t);
    switch (c) {
    case 1: g = id; break;
    case 2: g = two; break;
    default: g = id; break;
    }
}

void field(struct ops *o)
{
    for (uint32_t i = 0; i < 3; i++) _invariant(i <= 3) { o->g = id; }
}
