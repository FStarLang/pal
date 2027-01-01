#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include "join_names.h"

/* #610: runs of `if`s without `_ensures`, each condition reading what an
   earlier one may have written. Pulse joins such a write as a `match` on the
   condition over the old value, so without a name for each joined value the
   term doubles at every `if`. Each run is long enough that F* then does not
   finish. */

int32_t g;
static uint32_t sg;

/* In the arm of an `if`, which Pulse joins with the other arm: what both
   arms leave is kept. */
int32_t arm(int32_t x, int32_t y)
    _ensures(y <= 0 ==> return == 0)
    _ensures(y > 0 && 1 <= x && x <= 8 ==> return == x)
{
    int32_t r = 0;
    if (y > 0) {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
    }
    return r;
}

int32_t arm_bad(int32_t x, int32_t y)
    _ensures(y <= 0 || return == x)
{
    int32_t r = 0;
    if (y > 0) {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
    }
    return r;
}

/* The other arm writes the local too. */
int32_t arm_else(int32_t x, int32_t y)
    _ensures(y <= 0 ==> return == 20)
    _ensures(y > 0 ==> return <= 8)
{
    int32_t r = 0;
    if (y > 0) {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
    } else {
        r = 20;
    }
    return r;
}

int32_t arm_else_bad(int32_t x, int32_t y)
    _ensures(return <= 8)
{
    int32_t r = 0;
    if (y > 0) {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
    } else {
        r = 20;
    }
    return r;
}

/* Where the other arm branches too, a chain is left as Pulse joins it, at a
   length where that still finishes: here each arm has a local of its own, */
int32_t arms_apart(int32_t x, int32_t y)
    _ensures(y > 0 && 1 <= x && x <= 3 ==> return == x)
    _ensures(y <= 0 && 11 <= x && x <= 13 ==> return == x)
    _ensures(return >= 0 && return <= 13)
{
    int32_t r = 0;
    int32_t s = 0;
    if (y > 0) {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
    } else {
        if (s == 0 && x == 11) { s = 11; }
        if (s == 0 && x == 12) { s = 12; }
        if (s == 0 && x == 13) { s = 13; }
    }
    return y > 0 ? r : s;
}

/* and here both write the same one. */
int32_t arms_both(int32_t x, int32_t y, int32_t z)
    _ensures(y > 0 && 1 <= x && x <= 3 ==> return == x)
    _ensures(return >= 0 && return <= 7)
{
    int32_t r = 0;
    if (y > 0) {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
    } else {
        if (z > 0) {
            if (x == 7) { r = 7; }
        }
    }
    return r;
}

/* In an arm of an arm, with a cast, a typedef, a macro and `||` in the
   conditions. */
int32_t nested(int32_t x, int32_t y, int32_t z)
    _ensures(y > 0 && z > 0 && 1 <= x && x <= 8 ==> return == x)
    _ensures(return >= 0 && return <= 8)
{
    i32 r = 0;
    if (y > 0) {
        if (z > 0) {
            if (IS_FREE(r) && ((i32)x == 1 || x == 1 + 0)) { r = (i32)1; }
            if (IS_FREE(r) && ((i32)x == 2 || x == 2 + 0)) { r = (i32)2; }
            if (IS_FREE(r) && ((i32)x == 3 || x == 3 + 0)) { r = (i32)3; }
            if (IS_FREE(r) && ((i32)x == 4 || x == 4 + 0)) { r = (i32)4; }
            if (IS_FREE(r) && ((i32)x == 5 || x == 5 + 0)) { r = (i32)5; }
            if (IS_FREE(r) && ((i32)x == 6 || x == 6 + 0)) { r = (i32)6; }
            if (IS_FREE(r) && ((i32)x == 7 || x == 7 + 0)) { r = (i32)7; }
            if (IS_FREE(r) && ((i32)x == 8 || x == 8 + 0)) { r = (i32)8; }
        }
    }
    return r;
}

int32_t nested_bad(int32_t x, int32_t y, int32_t z)
    _ensures(return >= 1)
{
    i32 r = 0;
    if (y > 0) {
        if (z > 0) {
            if (IS_FREE(r) && ((i32)x == 1 || x == 1 + 0)) { r = (i32)1; }
            if (IS_FREE(r) && ((i32)x == 2 || x == 2 + 0)) { r = (i32)2; }
            if (IS_FREE(r) && ((i32)x == 3 || x == 3 + 0)) { r = (i32)3; }
            if (IS_FREE(r) && ((i32)x == 4 || x == 4 + 0)) { r = (i32)4; }
            if (IS_FREE(r) && ((i32)x == 5 || x == 5 + 0)) { r = (i32)5; }
            if (IS_FREE(r) && ((i32)x == 6 || x == 6 + 0)) { r = (i32)6; }
            if (IS_FREE(r) && ((i32)x == 7 || x == 7 + 0)) { r = (i32)7; }
            if (IS_FREE(r) && ((i32)x == 8 || x == 8 + 0)) { r = (i32)8; }
        }
    }
    return r;
}

/* Two locals written in an arm are left as Pulse joins them, at a length
   where that still finishes. */
int32_t flags(int32_t x, int32_t y)
    _ensures(y > 0 && 1 <= x && x <= 4 ==> return == x)
    _ensures(return >= 0 && return <= 4)
{
    int32_t r = 0;
    bool hit = false;
    if (y > 0) {
        if (!hit && x == 1) { hit = true; r = 1; }
        if (!hit && x == 2) { hit = true; r = 2; }
        if (!hit && x == 3) { hit = true; r = 3; }
        if (!hit && x == 4) { hit = true; r = 4; }
    }
    return r;
}

/* A struct's field store holds the old value in the new one, so a field
   chain in an arm is left as Pulse joins it too, at a length where that
   still finishes. */
int32_t struct_arm(int32_t x, int32_t y)
    _ensures(y > 0 && 1 <= x && x <= 3 ==> return == x)
    _ensures(return >= 0 && return <= 3)
{
    struct S s = {0, 7};
    if (y > 0) {
        if (s.r == 0 && x == 1) { s.r = 1; }
        if (s.r == 0 && x == 2) { s.r = 2; }
        if (s.r == 0 && x == 3) { s.r = 3; }
    }
    return s.pad == 7 ? s.r : -1;
}

/* An arm that also writes what a name cannot stand for, here an array, from
   a value an `if` inside it joined. */
int32_t arm_array(int32_t x, int32_t y, int32_t z)
    _requires(x >= 0)
    _ensures(y > 0 && z > 0 && 1 <= x && x <= 3 ==> return == x)
    _ensures(return >= 0 && return <= 3)
{
    int32_t r = 0;
    int32_t a[2] = {0, 0};
    if (y > 0) {
        if (z > 0) {
            if (r == 0 && x == 1) { r = 1; }
            if (r == 0 && x == 2) { r = 2; }
            if (r == 0 && x == 3) { r = 3; }
        }
        a[1] = r;
    }
    return a[1];
}

/* In the arm of an `if` with an `_ensures`, which is the join. */
int32_t annotated(int32_t x, int32_t y)
    _ensures(return >= 0 && return <= 12)
{
    int32_t r = 0;
    if (y > 0)
        _ensures(r >= 0 && r <= 12)
    {
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
        if (r == 0 && x == 9) { r = 9; }
        if (r == 0 && x == 10) { r = 10; }
        if (r == 0 && x == 11) { r = 11; }
        if (r == 0 && x == 12) { r = 12; }
    }
    return r;
}

/* A loop body, whose last statement is one of the `if`s. */
int32_t loop(int32_t x, uint32_t m)
    _ensures(return >= 0 && return <= 12)
{
    int32_t r = 0;
    uint32_t i = 0;
    while (i < m)
        _invariant(r >= 0 && r <= 12)
    {
        i++;
        r = 0;
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
        if (r == 0 && x == 9) { r = 9; }
        if (r == 0 && x == 10) { r = 10; }
        if (r == 0 && x == 11) { r = 11; }
        if (r == 0 && x == 12) { r = 12; }
    }
    return r;
}

int32_t loop_bad(int32_t x, uint32_t m)
    _ensures(return >= 0 && return <= 11)
{
    int32_t r = 0;
    for (uint32_t i = 0; i < m; i++)
        _invariant(r >= 0 && r <= 11)
    {
        r = 0;
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
        if (r == 0 && x == 9) { r = 9; }
        if (r == 0 && x == 10) { r = 10; }
        if (r == 0 && x == 11) { r = 11; }
        if (r == 0 && x == 12) { r = 12; }
    }
    return r;
}

/* A `case` of a `switch` with an `_ensures`, which is the join. */
int32_t in_case(int32_t x, int32_t y)
    _ensures(return >= 0 && return <= 12)
{
    int32_t r = 0;
    switch (y)
        _ensures(_live(r) && r >= 0 && r <= 12)
    {
    case 1:
        if (r == 0 && x == 1) { r = 1; }
        if (r == 0 && x == 2) { r = 2; }
        if (r == 0 && x == 3) { r = 3; }
        if (r == 0 && x == 4) { r = 4; }
        if (r == 0 && x == 5) { r = 5; }
        if (r == 0 && x == 6) { r = 6; }
        if (r == 0 && x == 7) { r = 7; }
        if (r == 0 && x == 8) { r = 8; }
        if (r == 0 && x == 9) { r = 9; }
        if (r == 0 && x == 10) { r = 10; }
        if (r == 0 && x == 11) { r = 11; }
        if (r == 0 && x == 12) { r = 12; }
        break;
    default:
        break;
    }
    return r;
}

/* What a pointer parameter points at. */
void ptr(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 || *p == x)
{
    if (*p == 0 && x == 1) { *p = 1; }
    if (*p == 0 && x == 2) { *p = 2; }
    if (*p == 0 && x == 3) { *p = 3; }
    if (*p == 0 && x == 4) { *p = 4; }
    if (*p == 0 && x == 5) { *p = 5; }
    if (*p == 0 && x == 6) { *p = 6; }
    if (*p == 0 && x == 7) { *p = 7; }
    if (*p == 0 && x == 8) { *p = 8; }
    if (*p == 0 && x == 9) { *p = 9; }
    if (*p == 0 && x == 10) { *p = 10; }
    if (*p == 0 && x == 11) { *p = 11; }
    if (*p == 0 && x == 12) { *p = 12; }
    if (*p == 0 && x == 13) { *p = 13; }
    if (*p == 0 && x == 14) { *p = 14; }
    if (*p == 0 && x == 15) { *p = 15; }
    if (*p == 0 && x == 16) { *p = 16; }
    if (*p == 0 && x == 17) { *p = 17; }
    if (*p == 0 && x == 18) { *p = 18; }
}

void ptr_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == x)
{
    if (*p == 0 && x == 1) { *p = 1; }
    if (*p == 0 && x == 2) { *p = 2; }
    if (*p == 0 && x == 3) { *p = 3; }
    if (*p == 0 && x == 4) { *p = 4; }
    if (*p == 0 && x == 5) { *p = 5; }
    if (*p == 0 && x == 6) { *p = 6; }
    if (*p == 0 && x == 7) { *p = 7; }
    if (*p == 0 && x == 8) { *p = 8; }
    if (*p == 0 && x == 9) { *p = 9; }
    if (*p == 0 && x == 10) { *p = 10; }
    if (*p == 0 && x == 11) { *p = 11; }
    if (*p == 0 && x == 12) { *p = 12; }
    if (*p == 0 && x == 13) { *p = 13; }
    if (*p == 0 && x == 14) { *p = 14; }
    if (*p == 0 && x == 15) { *p = 15; }
    if (*p == 0 && x == 16) { *p = 16; }
    if (*p == 0 && x == 17) { *p = 17; }
    if (*p == 0 && x == 18) { *p = 18; }
}

/* A field, in a struct in a struct, through a pointer parameter. */
void field(struct P *q, int32_t x)
    _requires(q->s.r == 0)
    _ensures(q->s.r == 0 || q->s.r == x)
    _ensures(q->s.pad == _old(q->s.pad) && q->tag == _old(q->tag))
{
    if (q->s.r == 0 && x == 1) { q->s.r = 1; }
    if (q->s.r == 0 && x == 2) { q->s.r = 2; }
    if (q->s.r == 0 && x == 3) { q->s.r = 3; }
    if (q->s.r == 0 && x == 4) { q->s.r = 4; }
    if (q->s.r == 0 && x == 5) { q->s.r = 5; }
    if (q->s.r == 0 && x == 6) { q->s.r = 6; }
    if (q->s.r == 0 && x == 7) { q->s.r = 7; }
    if (q->s.r == 0 && x == 8) { q->s.r = 8; }
    if (q->s.r == 0 && x == 9) { q->s.r = 9; }
    if (q->s.r == 0 && x == 10) { q->s.r = 10; }
    if (q->s.r == 0 && x == 11) { q->s.r = 11; }
    if (q->s.r == 0 && x == 12) { q->s.r = 12; }
}

void field_bad(struct P *q, int32_t x)
    _requires(q->s.r == 0)
    _ensures(q->s.pad == 0)
{
    if (q->s.r == 0 && x == 1) { q->s.r = 1; }
    if (q->s.r == 0 && x == 2) { q->s.r = 2; }
    if (q->s.r == 0 && x == 3) { q->s.r = 3; }
    if (q->s.r == 0 && x == 4) { q->s.r = 4; }
    if (q->s.r == 0 && x == 5) { q->s.r = 5; }
    if (q->s.r == 0 && x == 6) { q->s.r = 6; }
    if (q->s.r == 0 && x == 7) { q->s.r = 7; }
    if (q->s.r == 0 && x == 8) { q->s.r = 8; }
    if (q->s.r == 0 && x == 9) { q->s.r = 9; }
    if (q->s.r == 0 && x == 10) { q->s.r = 10; }
    if (q->s.r == 0 && x == 11) { q->s.r = 11; }
    if (q->s.r == 0 && x == 12) { q->s.r = 12; }
}

/* Globals: one with external linkage, and a `static` one in an arm. */
void global(int32_t x)
    _requires(g == 0)
    _ensures(g == 0 || g == x)
{
    if (g == 0 && x == 1) { g = 1; }
    if (g == 0 && x == 2) { g = 2; }
    if (g == 0 && x == 3) { g = 3; }
    if (g == 0 && x == 4) { g = 4; }
    if (g == 0 && x == 5) { g = 5; }
    if (g == 0 && x == 6) { g = 6; }
    if (g == 0 && x == 7) { g = 7; }
    if (g == 0 && x == 8) { g = 8; }
    if (g == 0 && x == 9) { g = 9; }
    if (g == 0 && x == 10) { g = 10; }
    if (g == 0 && x == 11) { g = 11; }
    if (g == 0 && x == 12) { g = 12; }
    if (g == 0 && x == 13) { g = 13; }
    if (g == 0 && x == 14) { g = 14; }
    if (g == 0 && x == 15) { g = 15; }
    if (g == 0 && x == 16) { g = 16; }
    if (g == 0 && x == 17) { g = 17; }
    if (g == 0 && x == 18) { g = 18; }
}

void global_bad(int32_t x)
    _requires(g == 0)
    _ensures(g == x)
{
    if (g == 0 && x == 1) { g = 1; }
    if (g == 0 && x == 2) { g = 2; }
    if (g == 0 && x == 3) { g = 3; }
    if (g == 0 && x == 4) { g = 4; }
    if (g == 0 && x == 5) { g = 5; }
    if (g == 0 && x == 6) { g = 6; }
    if (g == 0 && x == 7) { g = 7; }
    if (g == 0 && x == 8) { g = 8; }
    if (g == 0 && x == 9) { g = 9; }
    if (g == 0 && x == 10) { g = 10; }
    if (g == 0 && x == 11) { g = 11; }
    if (g == 0 && x == 12) { g = 12; }
    if (g == 0 && x == 13) { g = 13; }
    if (g == 0 && x == 14) { g = 14; }
    if (g == 0 && x == 15) { g = 15; }
    if (g == 0 && x == 16) { g = 16; }
    if (g == 0 && x == 17) { g = 17; }
    if (g == 0 && x == 18) { g = 18; }
}

uint32_t static_arm(int32_t x, int32_t y)
    _requires(sg == 0)
    _ensures(return <= 10 && return == sg)
{
    if (y > 0) {
        if (IS_FREE(sg) && x == 1) { sg = 1u; }
        if (IS_FREE(sg) && x == 2) { sg = 2u; }
        if (IS_FREE(sg) && x == 3) { sg = 3u; }
        if (IS_FREE(sg) && x == 4) { sg = 4u; }
        if (IS_FREE(sg) && x == 5) { sg = 5u; }
        if (IS_FREE(sg) && x == 6) { sg = 6u; }
        if (IS_FREE(sg) && x == 7) { sg = 7u; }
        if (IS_FREE(sg) && x == 8) { sg = 8u; }
        if (IS_FREE(sg) && x == 9) { sg = 9u; }
        if (IS_FREE(sg) && x == 10) { sg = 10u; }
    }
    return sg;
}

/* The last statement of a block is not followed by a name: Pulse checks its
   arms against what ends the block, here the postcondition, and keeps what
   each arm knows. */
int32_t nonneg(int32_t v)
    _ensures(return >= 0)
{
    return v < 0 ? 0 : v;
}

void last_call(int32_t *p, int32_t x, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (*p == 0 && x == 1) { *p = 1; }
    if (*p == 0 && x == 2) { *p = 2; }
    if (*p == 0 && x == 3) { *p = 3; }
    if (c > 0) { *p = nonneg(v); }
}

/* Nor is one followed only by what translates to nothing: a bare `return`,
   a `goto` to one, or an early `return` before it. */
void last_return(int32_t *p, int32_t x, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (*p == 0 && x == 1) { *p = 1; }
    if (*p == 0 && x == 2) { *p = 2; }
    if (*p == 0 && x == 3) { *p = 3; }
    if (c > 0) { *p = nonneg(v); }
    return;
}

void global_return(int32_t x, int32_t c, int32_t v)
    _requires(g == 0)
    _ensures(g >= 0)
{
    if (g == 0 && x == 1) { g = 1; }
    if (g == 0 && x == 2) { g = 2; }
    if (g == 0 && x == 3) { g = 3; }
    if (c > 0) { g = nonneg(v); }
    return;
}

void last_goto(int32_t *p, int32_t x, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (v == 12345) goto out;
    if (*p == 0 && x == 1) { *p = 1; }
    if (*p == 0 && x == 2) { *p = 2; }
    if (*p == 0 && x == 3) { *p = 3; }
    if (c > 0) { *p = nonneg(v); }
out:
    return;
}

void arm_return(int32_t *p, int32_t x, int32_t c, int32_t v, int32_t y)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (y > 0) {
        if (*p == 0 && x == 1) { *p = 1; }
        if (*p == 0 && x == 2) { *p = 2; }
        if (*p == 0 && x == 3) { *p = 3; }
        if (c > 0) { *p = nonneg(v); }
        return;
    }
}

void early_return(int32_t *p, int32_t x, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (v == 7) return;
    if (*p == 0 && x == 1) { *p = 1; }
    if (*p == 0 && x == 2) { *p = 2; }
    if (*p == 0 && x == 3) { *p = 3; }
    if (c > 0) { *p = nonneg(v); }
    return;
}

/* Nor does an arm that names end with a name where its `if` is in tail
   position: Pulse checks each arm of the `if` the arm ends with against what
   ends the block, and keeps what the callee's contract says of its result.
   At the end of a function, with a local, on a global, before `return;`,
   after an early `return`, in an arm of an `if` with `_ensures`, and in a
   `case` of a `switch` with `_ensures`. */
void tail_arm(int32_t *p, int32_t x, int32_t y, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (y > 0) {
        if (*p == 0 && x == 1) { *p = 1; }
        if (*p == 0 && x == 2) { *p = 2; }
        if (*p == 0 && x == 3) { *p = 3; }
        if (c > 0) { *p = nonneg(v); }
    }
}

void tail_arm_local(int32_t *p, int32_t x, int32_t y, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (y > 0) {
        int32_t t = v;
        if (*p == 0 && x == 1) { *p = 1; }
        if (*p == 0 && x == 2) { *p = 2; }
        if (*p == 0 && x == 3) { *p = 3; }
        if (c > 0) { *p = nonneg(t); }
    }
}

void tail_arm_global(int32_t x, int32_t y, int32_t c, int32_t v)
    _requires(g == 0)
    _ensures(g >= 0)
{
    if (y > 0) {
        if (g == 0 && x == 1) { g = 1; }
        if (g == 0 && x == 2) { g = 2; }
        if (g == 0 && x == 3) { g = 3; }
        if (c > 0) { g = nonneg(v); }
    }
}

void tail_arm_return(int32_t *p, int32_t x, int32_t y, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (y > 0) {
        if (*p == 0 && x == 1) { *p = 1; }
        if (*p == 0 && x == 2) { *p = 2; }
        if (*p == 0 && x == 3) { *p = 3; }
        if (c > 0) { *p = nonneg(v); }
    }
    return;
}

void tail_arm_early(int32_t *p, int32_t x, int32_t y, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (v == 7) return;
    if (y > 0) {
        if (*p == 0 && x == 1) { *p = 1; }
        if (*p == 0 && x == 2) { *p = 2; }
        if (*p == 0 && x == 3) { *p = 3; }
        if (c > 0) { *p = nonneg(v); }
    }
}

void tail_arm_annotated(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    if (z > 0)
        _ensures(*p >= 0)
    {
        if (y > 0) {
            if (*p == 0 && x == 1) { *p = 1; }
            if (*p == 0 && x == 2) { *p = 2; }
            if (*p == 0 && x == 3) { *p = 3; }
            if (c > 0) { *p = nonneg(v); }
        }
    }
    *p = *p + 0;
}

void tail_arm_case(int32_t *p, int32_t x, int32_t y, int32_t k, int32_t c, int32_t v)
    _requires(*p == 0)
    _ensures(*p >= 0)
{
    switch (k)
        _ensures(*p >= 0)
    {
    case 1:
        if (y > 0) {
            if (*p == 0 && x == 1) { *p = 1; }
            if (*p == 0 && x == 2) { *p = 2; }
            if (*p == 0 && x == 3) { *p = 3; }
            if (c > 0) { *p = nonneg(v); }
        }
        break;
    default:
        break;
    }
    *p = *p + 0;
}

/* But an `if` is in tail position only if nothing follows it in the code
   emitted: where the function releases a local after it, or gives back a
   parameter's storage, Pulse joins its arms, and an arm that binds its
   conditions has to end with a name (here in an arm of an arm). */
void nested_local(int32_t *p, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
    _ensures(y > 0 && z > 0 && 1 <= x && x <= 4 ==> *p == x)
{
    int32_t t = x;
    if (y > 0) {
        if (z > 0) {
            if (*p == 0 && t == 1) { *p = 1; }
            if (*p == 0 && t == 2) { *p = 2; }
            if (*p == 0 && t == 3) { *p = 3; }
            if (*p == 0 && t == 4) { *p = 4; }
        }
    }
}

void nested_counter(int32_t *p, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    uint32_t n = 0;
    n = n + 1;
    if (y > 0) {
        if (z > 0) {
            if (*p == 0 && x == 1) { *p = 1; }
            if (*p == 0 && x == 2) { *p = 2; }
            if (*p == 0 && x == 3) { *p = 3; }
        }
    }
}

void nested_early(int32_t *p, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    int32_t t = x;
    if (t == 99) return;
    if (y > 0) {
        if (z > 0) {
            if (*p == 0 && t == 1) { *p = 1; }
            if (*p == 0 && t == 2) { *p = 2; }
            if (*p == 0 && t == 3) { *p = 3; }
        }
    }
}

void nested_global_return(int32_t x, int32_t y, int32_t z)
    _requires(g == 0)
    _ensures(y <= 0 || z <= 0 ==> g == 0)
{
    int32_t t = x;
    if (y > 0) {
        if (z > 0) {
            if (g == 0 && t == 1) { g = 1; }
            if (g == 0 && t == 2) { g = 2; }
            if (g == 0 && t == 3) { g = 3; }
        }
    }
    return;
}

void nested_param(int32_t *p, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    x = x < 0 ? 0 : x;
    if (y > 0) {
        if (z > 0) {
            if (*p == 0 && x == 1) { *p = 1; }
            if (*p == 0 && x == 2) { *p = 2; }
            if (*p == 0 && x == 3) { *p = 3; }
        }
    }
}

void nested_cursor(int32_t *p, _array int32_t *a, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0 && a._length >= 2)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    a = a + 1;
    if (y > 0) {
        if (z > 0) {
            if (*p == 0 && x == 1) { *p = 1; }
            if (*p == 0 && x == 2) { *p = 2; }
            if (*p == 0 && x == 3) { *p = 3; }
        }
    }
}

/* An `_out` parameter written before the `if` leaves nothing to emit after
   it: the `if` is the tail. */
void nested_out(int32_t *p, _out int32_t *o, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
    _ensures(y > 0 && z > 0 && 1 <= x && x <= 3 ==> *p == x)
{
    *o = x;
    if (y > 0) {
        if (z > 0) {
            if (*p == 0 && x == 1) { *p = 1; }
            if (*p == 0 && x == 2) { *p = 2; }
            if (*p == 0 && x == 3) { *p = 3; }
        }
    }
}

/* Nor is one that appends to its arms after the `if` an arm ends with: here
   the unpacking of a refined parameter an arm calls with, which also follows
   the `if`, and the guard of a nullable pointer it tests. */
uint32_t buf_len(const buf *b)
    _ensures(return == b->len)
{
    return b->len;
}

void nested_refine_glob(buf *b, int32_t x, int32_t y, int32_t z)
    _requires(g == 0 && b->len <= b->cap)
    _ensures(y <= 0 || z <= 0 ==> g == 0)
{
    if (y > 0) {
        uint32_t n = buf_len(b);
        if (z > 0) {
            if (g == 0 && x == 1) { g = 1; }
            if (g == 0 && x == 2) { g = 2; }
            if (g == 0 && x == 3) { g = 3; }
        }
    }
}

void nested_refine_len(buf *b, int32_t x, int32_t y, int32_t z)
    _requires(b->len == 0 && b->cap >= 10)
    _ensures(y <= 0 || z <= 0 ==> b->len == 0)
{
    if (y > 0) {
        if (z > 0) {
            if (b->len == 0 && x == 1) { b->len = 1; }
            if (b->len == 0 && x == 2) { b->len = 2; }
            if (buf_len(b) == 0 && x == 3) { b->len = 3; }
        }
    }
}

void nested_nullable(_nullable int32_t *q, int32_t *p, int32_t x, int32_t y, int32_t z)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    if (q != NULL) {
        *q = 1;
        if (y > 0) {
            if (z > 0) {
                if (*p == 0 && x == 1) { *p = 1; }
                if (*p == 0 && x == 2) { *p = 2; }
                if (*p == 0 && x == 3) { *p = 3; }
            }
        }
    }
}

/* Nor is an `if` that the code around it adds to after it, at the end of
   the arm or body it ends: the release of a local declared before the last
   `if` of a loop body or of an arm that Pulse checks, moved into that `if`'s
   arms; the forgetting of a local set on one path only; and the view of a
   heap block filled on one path only, given up (with such a block, an arm
   names only from four links). */
void loop3_local(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t w, uint32_t m)
    _requires(*p == 0)
{
    uint32_t i = 0;
    while (i < m)
        _invariant(y <= 0 || z <= 0 ==> *p == 0)
    {
        i++;
        int32_t t = x;
        if (y > 0) {
            if (z > 0) {
                if (w > 0) {
                    if (*p == 0 && t == 1) { *p = 1; }
                    if (*p == 0 && t == 2) { *p = 2; }
                    if (*p == 0 && t == 3) { *p = 3; }
                }
            }
        }
    }
}

void annotated3_local(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t w, int32_t k)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    if (k > 0)
        _ensures(y <= 0 || z <= 0 ==> *p == 0)
    {
        int32_t t = x;
        if (y > 0) {
            if (z > 0) {
                if (w > 0) {
                    if (*p == 0 && t == 1) { *p = 1; }
                    if (*p == 0 && t == 2) { *p = 2; }
                    if (*p == 0 && t == 3) { *p = 3; }
                }
            }
        }
    }
}

void case3_local(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t w, int32_t k)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    switch (k)
        _ensures(y <= 0 || z <= 0 ==> *p == 0)
    {
    case 1: {
        int32_t t = x;
        if (y > 0) {
            if (z > 0) {
                if (w > 0) {
                    if (*p == 0 && t == 1) { *p = 1; }
                    if (*p == 0 && t == 2) { *p = 2; }
                    if (*p == 0 && t == 3) { *p = 3; }
                }
            }
        }
        break;
    }
    default:
        break;
    }
}

void loop_forget(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t w, uint32_t m)
    _requires(*p == 0)
{
    uint32_t i = 0;
    while (i < m)
        _invariant(y <= 0 || z <= 0 ==> *p == 0)
    {
        i++;
        int32_t *q;
        if (y > 0) {
            if (z > 0) {
                q = p;
                if (w > 0) {
                    if (*p == 0 && x == 1) { *p = 1; }
                    if (*p == 0 && x == 2) { *p = 2; }
                    if (*p == 0 && x == 3) { *p = 3; }
                }
            } else {
                q = p;
            }
        }
    }
}

void loop_noforget(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t w, uint32_t m)
    _requires(*p == 0)
{
    uint32_t i = 0;
    while (i < m)
        _invariant(y <= 0 || z <= 0 ==> *p == 0)
    {
        i++;
        int32_t *q;
        if (y > 0) {
            if (z > 0) {
                q = p;
                if (w > 0) {
                    if (*p == 0 && x == 1) { *p = 1; }
                    if (*p == 0 && x == 2) { *p = 2; }
                    if (*p == 0 && x == 3) { *p = 3; }
                }
            } else {
                q = p;
            }
        } else {
            q = p;
        }
    }
}

void annotated_forget(int32_t *p, int32_t x, int32_t y, int32_t z, int32_t w, int32_t k)
    _requires(*p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    int32_t *q;
    if (k > 0)
        _ensures(y <= 0 || z <= 0 ==> *p == 0)
    {
        if (y > 0) {
            if (z > 0) {
                q = p;
                if (w > 0) {
                    if (*p == 0 && x == 1) { *p = 1; }
                    if (*p == 0 && x == 2) { *p = 2; }
                    if (*p == 0 && x == 3) { *p = 3; }
                }
            } else {
                q = p;
            }
        }
    }
}

void heap_filled(size_t n, int32_t *p, int32_t x, int32_t y, int32_t z, int32_t c)
    _requires(3 <= n && n <= 100 && *p == 0)
    _ensures(y <= 0 || z <= 0 ==> *p == 0)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    if (c == 1)
        _ensures(y <= 0 || z <= 0 ==> *p == 0)
    {
        for (size_t k = 0; k < n; k++)
            _invariant(k <= n && *p == 0)
        {
            b[k] = 4;
        }
        if (y > 0) {
            if (z > 0) {
                if (*p == 0 && x == 1) { *p = 1; }
                if (*p == 0 && x == 2) { *p = 2; }
                if (*p == 0 && x == 3) { *p = 3; }
                if (*p == 0 && x == 4) { *p = 4; }
                if (*p == 0 && x == 5) { *p = 5; }
            }
        }
    }
    free(b);
}

/* Nor is an arm of the `if` that ends a loop body: Pulse checks it against
   the invariant, and the locals it declares are released in the arms of the
   `if` it ends with, where what each knows of a pointer it stepped is kept
   (#595). */
size_t peek(_array const char *p, char *out)
    _requires(p._length >= 1)
    _ensures(return < p._length);

void walk(_array char *s, size_t n)
    _requires(n < s._length && s._length <= 1000000000)
{
    const char *p = s;
    char *q = s;
    uint32_t seen = 0;
    while ((size_t)(p - s) < n)
        _invariant(q - s <= p - s && p - s <= n && s._length == _old(s._length))
    {
        if (*p == '&') {
            char v = 0;
            size_t a = 0;
            if (seen == 0 && v == 0) { seen = 1; }
            if (seen == 1 && v == 0) { seen = 2; }
            if (seen == 2 && v == 0) { seen = 3; }
            a = peek(p, &v);
            if (a != 0) { *q = v; ++q; ++p; }
            else { ++p; ++q; }
        } else {
            p = p + 1;
            q = q + 1;
        }
    }
}

/* A struct stored from a `?:` is an `if`, so an arm that stores one is not
   straight-line code. */
int32_t select_arms(int32_t y)
    _ensures(return >= 1 && return <= 2)
{
    struct S a = {1, 0};
    struct S b = {2, 0};
    struct S s = {0, 0};
    if (y > 0) {
        s.pad = 1;
        s = (s.r == 0 && y > 1) ? a : b;
        s = (s.r == 1 && y > 2) ? b : a;
        s = (s.r == 2 && y > 3) ? a : b;
    } else {
        s.pad = 2;
        s = (s.r == 0 && y < -1) ? b : a;
        s = (s.r == 2 && y < -2) ? a : b;
        s = (s.r == 1 && y < -3) ? b : a;
    }
    return s.r;
}

/* A store that reads what it writes is left as Pulse joins it in an arm and
   in a loop body, where naming it, or the condition before it, costs more
   than it saves. */
int32_t inc_arm(int32_t y)
    _ensures(return >= 0 && return <= 8)
{
    int32_t r = 0;
    if (y > 0) {
        if (r < 1) { r = r + 1; }
        if (r < 2) { r += 1; }
        if (r < 3) { r = r + 1; }
        if (r < 4) { r += 1; }
        if (r < 5) { r = r + 1; }
        if (r < 6) { r += 1; }
        if (r < 7) { r = r + 1; }
        if (r < 8) { r += 1; }
    }
    return r;
}

int32_t inc_loop(uint32_t m)
    _ensures(return >= 0 && return <= 12)
{
    int32_t r = 0;
    for (uint32_t i = 0; i < m; i++)
        _invariant(r >= 0 && r <= 12)
    {
        r = 0;
        if (r < 1) { r = r + 1; }
        if (r < 2) { r = r + 1; }
        if (r < 3) { r = r + 1; }
        if (r < 4) { r = r + 1; }
        if (r < 5) { r = r + 1; }
        if (r < 6) { r = r + 1; }
        if (r < 7) { r = r + 1; }
        if (r < 8) { r = r + 1; }
        if (r < 9) { r = r + 1; }
        if (r < 10) { r = r + 1; }
        if (r < 11) { r = r + 1; }
        if (r < 12) { r = r + 1; }
    }
    return r;
}

/* At the top level, as in #610 itself, at a length where the solver has to
   follow every link of the chain to prove the postcondition. */
int32_t top(int32_t x)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (r == 0 && x == 1) { r = 1; }
    if (r == 0 && x == 2) { r = 2; }
    if (r == 0 && x == 3) { r = 3; }
    if (r == 0 && x == 4) { r = 4; }
    if (r == 0 && x == 5) { r = 5; }
    if (r == 0 && x == 6) { r = 6; }
    if (r == 0 && x == 7) { r = 7; }
    if (r == 0 && x == 8) { r = 8; }
    if (r == 0 && x == 9) { r = 9; }
    if (r == 0 && x == 10) { r = 10; }
    if (r == 0 && x == 11) { r = 11; }
    if (r == 0 && x == 12) { r = 12; }
    if (r == 0 && x == 13) { r = 13; }
    if (r == 0 && x == 14) { r = 14; }
    if (r == 0 && x == 15) { r = 15; }
    if (r == 0 && x == 16) { r = 16; }
    if (r == 0 && x == 17) { r = 17; }
    if (r == 0 && x == 18) { r = 18; }
    if (r == 0 && x == 19) { r = 19; }
    if (r == 0 && x == 20) { r = 20; }
    if (r == 0 && x == 21) { r = 21; }
    if (r == 0 && x == 22) { r = 22; }
    if (r == 0 && x == 23) { r = 23; }
    if (r == 0 && x == 24) { r = 24; }
    if (r == 0 && x == 25) { r = 25; }
    if (r == 0 && x == 26) { r = 26; }
    if (r == 0 && x == 27) { r = 27; }
    if (r == 0 && x == 28) { r = 28; }
    if (r == 0 && x == 29) { r = 29; }
    if (r == 0 && x == 30) { r = 30; }
    if (r == 0 && x == 31) { r = 31; }
    if (r == 0 && x == 32) { r = 32; }
    if (r == 0 && x == 33) { r = 33; }
    if (r == 0 && x == 34) { r = 34; }
    if (r == 0 && x == 35) { r = 35; }
    if (r == 0 && x == 36) { r = 36; }
    if (r == 0 && x == 37) { r = 37; }
    if (r == 0 && x == 38) { r = 38; }
    if (r == 0 && x == 39) { r = 39; }
    if (r == 0 && x == 40) { r = 40; }
    if (r == 0 && x == 41) { r = 41; }
    if (r == 0 && x == 42) { r = 42; }
    if (r == 0 && x == 43) { r = 43; }
    if (r == 0 && x == 44) { r = 44; }
    if (r == 0 && x == 45) { r = 45; }
    if (r == 0 && x == 46) { r = 46; }
    if (r == 0 && x == 47) { r = 47; }
    if (r == 0 && x == 48) { r = 48; }
    if (r == 0 && x == 49) { r = 49; }
    if (r == 0 && x == 50) { r = 50; }
    if (r == 0 && x == 51) { r = 51; }
    if (r == 0 && x == 52) { r = 52; }
    if (r == 0 && x == 53) { r = 53; }
    if (r == 0 && x == 54) { r = 54; }
    if (r == 0 && x == 55) { r = 55; }
    if (r == 0 && x == 56) { r = 56; }
    if (r == 0 && x == 57) { r = 57; }
    if (r == 0 && x == 58) { r = 58; }
    if (r == 0 && x == 59) { r = 59; }
    if (r == 0 && x == 60) { r = 60; }
    if (r == 0 && x == 61) { r = 61; }
    if (r == 0 && x == 62) { r = 62; }
    if (r == 0 && x == 63) { r = 63; }
    if (r == 0 && x == 64) { r = 64; }
    return r;
}

/* The arms of an `if` that returns, into each of which the code after it
   is copied, join nothing, here reached by a `goto` from a loop body's arm. */
int32_t tail_goto(int32_t x, int32_t y, uint32_t m)
    _ensures(return >= 0)
{
    int32_t r = 0;
    {
        for (uint32_t i = 0; i < m; i++)
            _invariant(r == 0)
        {
            if (y > 0) { goto out; }
        }
    }
out:
    if (y == 5) return 0;
    if (r == 0 && x == 1) { r = 1; }
    if (r == 0 && x == 2) { r = 2; }
    if (r == 0 && x == 3) { r = 3; }
    if (r == 0 && x == 4) { r = 4; }
    if (r == 0 && x == 5) { r = 5; }
    if (r == 0 && x == 6) { r = 6; }
    if (r == 0 && x == 7) { r = 7; }
    if (r == 0 && x == 8) { r = 8; }
    if (r == 0 && x == 9) { r = 9; }
    if (r == 0 && x == 10) { r = 10; }
    if (r == 0 && x == 11) { r = 11; }
    if (r == 0 && x == 12) { r = 12; }
    if (r == 0 && x == 13) { r = 13; }
    if (r == 0 && x == 14) { r = 14; }
    if (r == 0 && x == 15) { r = 15; }
    if (r == 0 && x == 16) { r = 16; }
    return r;
}

int32_t top_bad(int32_t x)
    _ensures(return >= 1)
{
    int32_t r = 0;
    if (r == 0 && x == 1) { r = 1; }
    if (r == 0 && x == 2) { r = 2; }
    if (r == 0 && x == 3) { r = 3; }
    if (r == 0 && x == 4) { r = 4; }
    if (r == 0 && x == 5) { r = 5; }
    if (r == 0 && x == 6) { r = 6; }
    if (r == 0 && x == 7) { r = 7; }
    if (r == 0 && x == 8) { r = 8; }
    if (r == 0 && x == 9) { r = 9; }
    if (r == 0 && x == 10) { r = 10; }
    return r;
}
