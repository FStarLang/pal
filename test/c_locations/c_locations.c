#include "pal.h"
#include <stdint.h>
#include <stddef.h>
#include "c_locations.h"

/* F*'s errors name the C line they come from (issue #679): each `_bad`
   function fails to verify, and expected-c-locations.txt gives the C
   location F*'s output must name for it. */

/* A postcondition is checked where the function returns. */
int32_t ens_ret_bad(int32_t x)
    _requires(x > 0 && x < 100)
    _ensures(return > x)
{
    int32_t y = x;
    return y;
}

/* ... or, with no `return`, at its last statement. */
void ens_void_bad(int32_t *p)
    _ensures(*p == 5)
{
    *p = 4;
}

/* ... at the `return` of the path that breaks it, here the one after the
   `if`, which is translated into the `else` arm. */
int32_t ens_branch_bad(int32_t x)
    _requires(x > -100 && x < 100)
    _ensures(return > 0)
{
    if (x > 0) {
        return x;
    }
    return x - 1;
}

void callee(int32_t x)
    _requires(x > 10)
{
}

/* A precondition is checked at the call. */
void call_bad(int32_t x)
    _requires(x > 0 && x < 100)
{
    int32_t y = x + 1;
    callee(y);
}

void assert_bad(int32_t x)
    _requires(x > 0 && x < 100)
{
    int32_t y = x + 1;
    _assert(y > 50);
}

/* An invariant that does not hold on entry is reported at the invariant. */
void inv_entry_bad(uint32_t n)
{
    uint32_t i = 1;
    while (i < n)
        _invariant(_live(i) && i == 0)
    {
        i = 0;
    }
}

/* One the body does not keep, at the body's last statement. */
void inv_keep_bad(uint32_t n)
{
    uint32_t i = 0;
    while (i < n)
        _invariant(_live(i) && i <= 5)
    {
        i++;
    }
}

/* A label's `_ensures` is checked on each path to it: here the copy of the
   label's code in the path that falls through. */
int32_t label_bad(int32_t x)
    _requires(x >= 0 && x < 100)
{
    int32_t r = x;
    if (x > 5) goto out;
    r = 0;
out: _ensures(_live(r) && r > 0)
    return r;
}

/* A label that several `goto`s reach is one join, checked at each `goto`. */
int32_t label_join_bad(int32_t x)
    _requires(x >= 0 && x < 100)
{
    int32_t err = 0;
    if (x == 1) { err = 1; goto out; }
    if (x == 2) { err = -2; goto out; }
    err = 3;
out: _ensures(err >= 0)
    return err;
}

/* An `if`'s `_ensures` is checked at the end of the arm that breaks it. */
int32_t if_ens_bad(int32_t x)
    _requires(x > -100 && x < 100)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(_live(r) && r > 1)
    {
        r = x;
    } else {
        r = 2;
    }
    return r;
}

/* A `switch`'s, at the end of the case that breaks it. */
int32_t switch_bad(int32_t version, int32_t value)
    _requires(version == 2 && value >= 0)
{
    int32_t result = -1;
    switch (version)
        _ensures(_live(result) && result > 0)
    {
    case 1:
        result = -2;
        break;
    case 2:
        result = value;
        break;
    }
    return result;
}

/* An index that may be out of bounds. */
int32_t oob_bad(_array int32_t *a, size_t n, size_t i)
    _requires(a._length == n && i <= n)
{
    return a[i];
}

/* A loop's `_ensures` is what each `break` must establish. */
void loop_ens_bad(uint32_t n)
{
    uint32_t i = 0;
    while (i < n)
        _invariant(_live(i))
        _ensures(i > 100)
    {
        if (i == 3) break;
        i++;
    }
}

/* Macros: what a macro expands to is placed where it is used, including a
   macro defined in a header, one that spans several lines, and annotations
   in a macro. */
#define BUMP(v) ((v) + 1)
#define CHECK_POSITIVE(v) _assert((v) > 0)
#define ADD_BOTH(a, b, k) \
    {                     \
        (a) = (a) + (k);  \
        (b) = (b) + (k);  \
    }

void macro_assert_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t y = BUMP(x);
    CHECK_POSITIVE(y);
}

void macro_lines_bad(int32_t a, int32_t b)
    _requires(a > -10 && a < 10)
{
    ADD_BOTH(a,
             b, 1)
}

void hdr_macro_bad(int32_t x)
    _requires(x > -100 && x < 100)
{
    int32_t y = x;
    HDR_TWICE(y);
    HDR_ASSERT_SMALL(y);
}

/* Code from a header function is placed in the header. */
int32_t hdr_user(int32_t x)
    _requires(x > -50 && x < 50)
{
    int32_t a = hdr_double(x);
    return hdr_inc_bad(a);
}

/* A statement over several lines, here one that may overflow, is placed at
   its first; several statements on one line each at their own column. */
int32_t multi_line_bad(int32_t a, int32_t b)
{
    int32_t s =
        a +
        b;
    return s;
}

void one_line_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t y = x; _assert(y > -20); _assert(y > 0);
}

/* A failure inside inline Pulse is placed at its statement. */
void ghost_bad(void)
{
    _ghost_stmt(
        assert pure (1 == 1);
        assert pure (1 == 2)
    );
}

/* A failure after a block that ends the body is the block's statement's,
   not that of a statement inside it. */
void loop_last_bad(uint32_t n, uint32_t *p)
    _ensures(*p == 7)
{
    uint32_t i = 0;
    while (i < n)
        _invariant(_live(i) && _live(*p))
    {
        *p = 1;
        i++;
    }
}

void if_last_bad(int32_t x, int32_t *p)
    _ensures(*p == 7)
{
    int32_t y = x;
    if (y > 0) {
        *p = 1;
    } else {
        *p = 2;
    }
}

void switch_last_bad(int32_t x, int32_t *p)
    _ensures(*p == 7)
{
    switch (x) {
    case 1:
        *p = 1;
        break;
    default:
        *p = 2;
        break;
    }
}

/* `#line` changes what the compiler reports, but not where the code is:
   pal places it at its physical line, as its own diagnostics do. */
void line_directive_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
#line 900 "renamed.c"
    _assert(x > 0);
}
