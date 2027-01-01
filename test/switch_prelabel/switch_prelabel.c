#include "pal.h"
#include <stdint.h>
#include "scratch.h"

/*
 * A switch jumps to one of its labels, past anything before the first one
 * (C17 6.8.4.2p7). A declaration there still declares its object for the
 * cases, but gives it no value: each case has to write it before reading it.
 * See `switch_prelabel_reject` for what is refused there.
 */

struct pair {
    int32_t a;
    int32_t b;
};

void fill(_out int32_t *p)
    _ensures(*p == 5)
{
    *p = 5;
}

/* The issue's switch, with `t` written before it is read. The clause keeps
   only `_live(r)` past the switch, so the value is checked in the case. */
int32_t issue_written(int32_t v)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r))
    {
        int32_t t;
    case 1: r = 0;
    default: t = 5; r = t; _assert(r == 5);
    }
    return r;
}

/* Must fail. */
int32_t issue_written_bad(int32_t v)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r))
    {
        int32_t t;
    case 1: r = 0;
    default: t = 5; r = t; _assert(r == 6);
    }
    return r;
}

/* A struct, an array and two objects in one declaration, in a switch that
   becomes a `match`. */
int32_t match_written(int32_t v)
    _ensures(return == 7)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r == 7)
    {
        struct pair p;
        int32_t arr[2];
        int32_t x, y;
    case 1:
        p.a = 1; p.b = 2; arr[0] = 3; arr[1] = 1; x = 0; y = 0;
        r = p.a + p.b + arr[0] + arr[1] + x + y;
        break;
    default:
        p.a = 0; p.b = 0; arr[0] = 0; arr[1] = 0; x = 3; y = 4;
        r = p.a + p.b + arr[0] + arr[1] + x + y;
        break;
    }
    return r;
}

/* Must fail: case 1 adds up to 7, not 8. */
int32_t match_written_bad(int32_t v)
    _ensures(return == 8)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && (v == 1 ==> r == 8))
    {
        struct pair p;
        int32_t arr[2];
        int32_t x, y;
    case 1:
        p.a = 1; p.b = 2; arr[0] = 3; arr[1] = 1; x = 0; y = 0;
        r = p.a + p.b + arr[0] + arr[1] + x + y;
        break;
    default:
        p.a = 0; p.b = 0; arr[0] = 0; arr[1] = 0; x = 4; y = 4;
        r = p.a + p.b + arr[0] + arr[1] + x + y;
        break;
    }
    return r;
}

/* Written through its address by a callee, in a switch without `_ensures`,
   which keeps nothing of `r` past its cases: each case checks it. */
void filled(int32_t v)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t t;
    case 1: fill(&t); r = t; _assert(r == 5); break;
    case 2: fill(&t); r = t; _assert(r == 5); break;
    default: t = 5; r = t; _assert(r == 5); break;
    }
}

/* Must fail. */
void filled_bad(int32_t v)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t t;
    case 1: fill(&t); r = t; _assert(r == 5); break;
    case 2: fill(&t); r = t; _assert(r == 6); break;
    default: t = 5; r = t; _assert(r == 5); break;
    }
}

/* The declaration comes from a macro; one case and a `default`. */
int32_t one_case(int32_t v)
    _ensures(return == 2)
{
    int32_t r = 0;
    switch (v)
    {
        SCRATCH(t);
    case 1: t = 2; r = t; break;
    default: t = 2; r = t; break;
    }
    return r;
}

/* Must fail. */
int32_t one_case_bad(int32_t v)
    _ensures(return == 2)
{
    int32_t r = 0;
    switch (v)
    {
        SCRATCH(t);
    case 1: t = 3; r = t; break;
    default: t = 2; r = t; break;
    }
    return r;
}

/* Statements that do nothing are skipped: they never run, so the assertion
   is not checked and `t` is not read before it is written. So is a
   declaration PAL ignores. */
int32_t no_effect(int32_t v)
    _ensures(return == 3)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t t;
        ;
        (void)t;
        _assert(r == 1);
        TRACE(v);
        DBG(v);
        {}
        __asm__ volatile("" ::: "memory");
        int32_t dbg _pal_ignore = 0;
    case 1: t = 1; r = t;
    default: t = 3; r = t;
    }
    return r;
}

/* Must fail. */
int32_t no_effect_bad(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t t;
        ;
        (void)t;
        _assert(r == 1);
        TRACE(v);
        DBG(v);
        {}
        __asm__ volatile("" ::: "memory");
        int32_t dbg _pal_ignore = 0;
    case 1: t = 1; r = t;
    default: t = 3; r = t;
    }
    return r;
}

/* A `static const` is initialized before the program starts, not where it
   is declared; a typedef and a static assertion do nothing at run time. */
int32_t kept_decls(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        static const int32_t five = 5;
        typedef int32_t count_t;
        _Static_assert(sizeof(count_t) == 4, "count_t");
    case 1: { count_t c = five; r = c; break; }
    default: r = five; break;
    }
    return r;
}

/* Must fail. */
int32_t kept_decls_bad(int32_t v)
    _ensures(return == 4)
{
    int32_t r = 0;
    switch (v)
    {
        static const int32_t five = 5;
        typedef int32_t count_t;
    case 1: { count_t c = five; r = c; break; }
    default: r = five; break;
    }
    return r;
}

/* A switch in a loop body declares its object on every iteration. */
int32_t in_loop(int32_t n)
    _requires(0 <= n && n <= 100)
    _ensures(return == n)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && _live(i) && 0 <= i && i <= n && r == i)
    {
        switch (i % 2)
        {
            int32_t step;
        case 0: step = 1; r = r + step; break;
        default: step = 1; r = r + step; break;
        }
    }
    return r;
}

/* Must fail: odd steps add 2. */
int32_t in_loop_bad(int32_t n)
    _requires(0 <= n && n <= 100)
    _ensures(return == n)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && _live(i) && 0 <= i && i <= n && r <= 2 * i)
    {
        switch (i % 2)
        {
            int32_t step;
        case 0: step = 1; r = r + step; break;
        default: step = 2; r = r + step; break;
        }
    }
    return r;
}

/* An inner switch with its own declaration, in a case of the outer one. */
int32_t nested(int32_t v, int32_t w)
    _ensures(return == 9)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t outer;
    case 1:
        outer = 4;
        switch (w)
        {
            int32_t inner;
        case 1: inner = 5; r = outer + inner; break;
        default: inner = 5; r = outer + inner; break;
        }
        break;
    default:
        outer = 9; r = outer; break;
    }
    return r;
}

/* Must fail. */
int32_t nested_bad(int32_t v, int32_t w)
    _ensures(return == 9)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t outer;
    case 1:
        outer = 4;
        switch (w)
        {
            int32_t inner;
        case 1: inner = 5; r = outer + inner; break;
        default: inner = 4; r = outer + inner; break;
        }
        break;
    default:
        outer = 9; r = outer; break;
    }
    return r;
}
