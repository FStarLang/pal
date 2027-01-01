#include "pal.h"
#include <stdint.h>
#include "location_comments.h"

/* The `// file.c:line` comment nearest above the line F* reports an error at
   names the C to look at (expected-location-comments.txt). */

/* An `if` without `else`: on the path that skips it, the `if` fails. */
int32_t no_else_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
        r = 1;
    }
    return r;
}

void no_else_last_bad(int32_t *p, int32_t x)
    _requires(x > -10 && x < 10)
    _ensures(*p == 5)
{
    *p = 4;
    if (x > 0) {
        *p = 5;
    }
}

void else_if_bad(int32_t *p, int32_t x)
    _requires(x > -10 && x < 10)
    _ensures(*p > 0)
{
    *p = 0;
    if (x > 5) {
        *p = 1;
    } else if (x > 0) {
        *p = 2;
    }
}

int32_t nested_in_else_bad(int32_t x, int32_t y)
    _requires(x > -10 && x < 10 && y > -10 && y < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
        r = 1;
    } else {
        r = 0;
        if (y > 0) {
            r = 1;
        }
    }
    return r;
}

int32_t nested_in_then_bad(int32_t x, int32_t y)
    _requires(x > -10 && x < 10 && y > -10 && y < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
        r = 0;
        if (y > 0) {
            r = 1;
        }
    } else {
        r = 1;
    }
    return r;
}

int32_t in_case_bad(int32_t x, int32_t y)
    _requires(x >= 0 && x < 10 && y > -10 && y < 10)
{
    int32_t r = 1;
    switch (x)
        _ensures(_live(r) && r == 1)
    {
    case 0:
        r = 0;
        if (y > 0) {
            r = 1;
        }
        break;
    default:
        break;
    }
    return r;
}

/* An arm that fails does so at its own last statement. */
int32_t then_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 1;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
        r = 2;
    }
    return r;
}

int32_t else_arm_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
        r = 1;
    } else {
        r = 2;
    }
    return r;
}

int32_t then_arm_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
        r = 2;
    } else {
        r = 1;
    }
    return r;
}

int32_t empty_then_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r == 1)
    {
    } else {
        r = 1;
    }
    return r;
}

void else_if_arm_bad(int32_t *p, int32_t x)
    _requires(x > -10 && x < 10)
    _ensures(*p > 0)
{
    *p = 0;
    if (x > 5) {
        *p = 1;
    } else if (x > 0) {
        *p = -2;
    } else {
        *p = 3;
    }
}

/* A switch: a case, and the default the C leaves out. */
int32_t case_bad(int32_t x)
    _requires(x >= 0 && x < 10)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r > 0)
    {
    case 0:
        r = 1;
        break;
    case 1:
        r = -2;
        break;
    default:
        r = 3;
        break;
    }
    return r;
}

int32_t no_default_bad(int32_t x)
    _requires(x >= 0 && x < 10)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r > 0)
    {
    case 0:
        r = 1;
        break;
    case 1:
        r = 2;
        break;
    }
    return r;
}

/* Loops: an `if` without `else` ending the body, or inside it; a do-while. */
void loop_if_bad(int32_t n)
    _requires(n >= 0 && n < 10)
{
    int32_t s = 0;
    int32_t i = 0;
    while (i < n)
        _invariant(_live(s) && _live(i) && s == 1 && i >= 0 && i <= n)
    {
        i = i + 1;
        if (i > 2) {
            s = 1;
        }
    }
}

void loop_if_then_bad(int32_t n)
    _requires(n >= 0 && n < 10)
{
    int32_t s = 0;
    int32_t i = 0;
    while (i < n)
        _invariant(_live(s) && _live(i) && s == 0 && i >= 0 && i <= n)
    {
        i = i + 1;
        if (i > 2) {
            s = 1;
        }
    }
}

void do_while_bad(int32_t *p, int32_t n)
    _requires(n > 0 && n < 10)
{
    int32_t i = 0;
    *p = 0;
    do
        _invariant(_live(i) && *p == 0 && i >= 0 && i <= n)
    {
        i = i + 1;
        if (i == 3) {
            *p = 2;
        }
    } while (i < n);
}

/* A label's `_ensures`, after an `if` without `else`. */
int32_t label_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 0;
    if (x > 5) {
        r = 1;
        goto done;
    }
    if (x > 0) {
        r = 1;
    }
done: _ensures(_live(r) && r == 1)
    return r;
}

/* A body with no code fails at its `{`, whichever clause it breaks: the
   function. `;` and `{}` are no code. */
#define ENSURES_TWO(p) _ensures(*p == 2)

void empty_bad(int32_t *p)
    _requires(*p == 1)
    _ensures(*p == 2)
{
    ;
    {}
}

void empty_first_bad(int32_t *p)
    _requires(*p == 1)
    _ensures(*p == 2)
    _ensures(*p == 1)
{
}

void empty_second_bad(int32_t *p)
    _requires(*p == 1)
    _ensures(*p == 1)
    _ensures(*p == 2)
{
}

void empty_macro_bad(int32_t *p)
    _requires(*p == 1)
    ENSURES_TWO(p)
{
}

void return_first_bad(int32_t *p)
    _requires(*p == 1)
    _ensures(*p == 2)
    _ensures(*p == 1)
{
    return;
}

void one_line_bad(int32_t *p) _requires(*p == 1) _ensures(*p == 2) {}

/* A body with only a ghost statement ends at it. */
void ghost_only_bad(int32_t *p)
    _requires(*p == 1)
    _ensures(*p == 2)
{
    _ghost_stmt(assert pure (1 == 1));
}

void empty_plain(void)
{
}

void empty_requires(int32_t x)
    _requires(x > 0)
{
}

/* Code that verifies: an explicit `else`, a loop, a header's function. */
int32_t passing(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r >= 0)
    {
        r = x;
    } else {
        r = 0;
    }
    int32_t i = 0;
    while (i < 3)
        _invariant(_live(i) && i >= 0 && i <= 3)
    {
        i = i + 1;
    }
    return r;
}

int32_t uses_header(int32_t x)
    _requires(x > 0 && x < 10)
{
    return header_bad(x);
}
