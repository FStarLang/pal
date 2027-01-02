#include "pal.h"
#include <stdint.h>

/*
 * A switch `_ensures` holds at the end of the switch. A case that falls
 * through into the next one does not have to establish it, and neither does
 * the state before the switch, unless no case matches.
 */

/* The issue's shape: case 1 falls through into case 2 (#618). */
int32_t issue_fall(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1;
    case 2: r = a; break;
    default: r = 0; break;
    }
    return r;
}

/* Must fail: case 1 falls into a case that makes the clause false. */
int32_t issue_fall_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1;
    case 2: r = -a - 1; break;
    default: r = 0; break;
    }
    return r;
}

/* The clause is false between the cases, and true at the end. */
int32_t false_between(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = (a > 5) ? -7 : -8;
    case 2: r = a; break;
    default: r = 0; break;
    }
    return r;
}

/* Must fail: the case it falls into keeps the false value. */
int32_t false_between_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = -7;
    case 2: break;
    default: r = a; break;
    }
    return r;
}

/* The case fallen into starts from what the case before it did. */
int32_t state_carried(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(v == 1 ==> return == 10 + a)
    _ensures(v == 2 ==> return == a)
    _ensures(v != 1 && v != 2 ==> return == 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r))
        _ensures(v == 1 ==> r == 10 + a)
        _ensures(v == 2 ==> r == a)
        _ensures(v != 1 && v != 2 ==> r == 0)
    {
    case 1: r = 10;
    case 2: r = r + a; break;
    }
    return r;
}

/* Must fail: as if case 1 had not run. */
int32_t state_carried_bad(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && (v == 1 ==> r == a))
    {
    case 1: r = 10;
    case 2: r = r + a; break;
    }
    return r;
}

/* A chain: case 3 runs cases 2 and 1 as well. */
int32_t chain(int32_t v)
    _ensures(1 <= v && v <= 3 ==> return == v)
    _ensures((v < 1 || v > 3) ==> return == 0)
{
    int32_t n = 0;
    switch (v)
        _ensures(_live(n))
        _ensures(1 <= v && v <= 3 ==> n == v)
        _ensures((v < 1 || v > 3) ==> n == 0)
    {
    case 3: n = n + 1;
    case 2:
        n = n + 1;
        __attribute__((fallthrough));
    case 1: n = n + 1; break;
    default: break;
    }
    return n;
}

/* Must fail: case 3 runs the two cases after it too. */
int32_t chain_bad(int32_t v)
{
    int32_t n = 0;
    switch (v)
        _ensures(_live(n) && (v == 3 ==> n == 2))
    {
    case 3: n = n + 1;
    case 2: n = n + 1;
    case 1: n = n + 1; break;
    default: break;
    }
    return n;
}

/* Two labels on a case that falls into `default`, which is the last case
   and has no `break`. */
int32_t into_default(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
    case 4: r = -1;
    default: r = a;
    }
    return r;
}

/* Must fail: `default` makes the clause false, also for cases 1 and 4. */
int32_t into_default_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && (v == 4 ==> r >= 0))
    {
    case 1:
    case 4: r = a;
    default: r = -1;
    }
    return r;
}

/* The last case has no `break`, and there is no `default`: where no case
   matches, the clause has to hold before the switch, and it does. */
int32_t off_end(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    case 2: r = -1;
    case 3: r = a;
    }
    return r;
}

/* Must fail: where no case matches, `r` is still -1. */
int32_t off_end_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    case 2: r = -1;
    case 3: r = a;
    }
    return r;
}

/* Case 1 falls into a case that returns, so neither reaches the end. */
int32_t into_return(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= -2)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = -1;
    case 2: return -2;
    default: r = a; break;
    }
    _assert(v != 1 && v != 2);
    return r;
}

/* Must fail: the value returned through the fall-through is -2. */
int32_t into_return_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= -1)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = -1;
    case 2: return -2;
    default: r = a; break;
    }
    return r;
}

/* Case 1 falls into a case that leaves by `goto`. */
int32_t into_goto(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= -1)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && 0 <= r && r <= 100)
    {
    case 1: r = -1;
    case 2: goto out;
    default: r = a; break;
    }
    r = r + 1;
out: _ensures(_live(r) && r >= -1)
    return r;
}

/* Must fail: the `goto` leaves with `r == -1` from case 1. */
int32_t into_goto_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = -1;
    case 2: goto out;
    default: r = a; break;
    }
out: _ensures(_live(r))
    return r;
}

/* A `return` before the end of a case, whose arm may still reach the end of
   the switch, tells the join nothing. Such a switch keeps one `if` per case:
   the clause holds before the switch, and after it, the path that returned
   is known not to have reached it. */
int32_t mid_return(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: if (a == 0) return 0; r = 1;
    case 2: r = r + a; break;
    default: break;
    }
    _assert(v != 1 || a != 0);
    return r;
}

int32_t mid_return_post(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(v == 1 && a == 0 ==> return == 7)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && 0 <= r && r <= 101)
    {
    case 1: if (a == 0) return 7; r = 1;
    case 2: r = r + a; break;
    default: break;
    }
    return r;
}

/* Must fail: case 1 may still reach the end of the switch. */
int32_t mid_return_bad(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: if (a == 0) return 0; r = 1;
    case 2: r = r + a; break;
    default: break;
    }
    _assert(v != 1);
    return r;
}

/* A `goto` before the end of case 1, which falls into a case that returns:
   every path of case 1's arm leaves, so neither case reaches the join. */
int32_t mid_goto(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: if (a == 0) goto out; r = 1;
    case 2: return 5;
    default: r = a; break;
    }
    _assert(v != 1 && v != 2);
out: _ensures(_live(r) && r >= 0)
    return r;
}

/* Must fail: the `goto` reaches `out` with `v == 1`. */
int32_t mid_goto_bad(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: if (a == 0) goto out; r = 1;
    case 2: return 5;
    default: r = a; break;
    }
out: _ensures(_live(r) && r >= 0)
    _assert(v != 1);
    return r;
}

/* Both arms of case 1's last `if` return, so it never falls through. Such a
   switch keeps one `if` per case, as does one whose case ends in a `switch`
   that may leave: the clause holds before the switch, and after it, case 1
   is known not to have run. */
int32_t always_returns(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: if (a == 0) return 1; else return 2;
    case 2: return 3;
    default: r = a; break;
    }
    _assert(v != 1 && v != 2);
    return r;
}

/* Must fail: `default` still reaches the end of the switch. */
int32_t always_returns_bad(int32_t v, int32_t a)
    _requires(a >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: if (a == 0) return 1; else return 2;
    case 2: return 3;
    default: r = a; break;
    }
    _assert(v == 1);
    return r;
}

int32_t switch_returns(int32_t v, int32_t w, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
        switch (w) {
        case 1: return 1;
        default: return 2;
        }
    case 2: return 3;
    default: r = a; break;
    }
    _assert(v != 1 && v != 2);
    return r;
}

/* A case that another falls into and that holds a `switch` would be copied
   with it, and nested switches would copy each other: such a switch keeps
   one `if` per case, and the clause holds before it. */
int32_t switch_copied(int32_t v, int32_t w, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && 0 <= r && r <= 100)
    {
    case 1: r = 1;
    case 2:
        switch (w)
            _ensures(_live(r) && 0 <= r && r <= 100)
        {
        case 1: r = -1;
        case 2: r = a; break;
        default: r = 0; break;
        }
        break;
    default: break;
    }
    return r;
}

/* Must fail: case 1 runs the inner switch too, which sets `r` to `a`. */
int32_t switch_copied_bad(int32_t v, int32_t w, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && (v == 1 ==> r <= 1))
    {
    case 1: r = 1;
    case 2:
        switch (w)
            _ensures(_live(r) && 0 <= r && r <= 100)
        {
        case 1: r = -1;
        case 2: r = a; break;
        default: r = 0; break;
        }
        break;
    default: break;
    }
    return r;
}

/* Empty blocks as cases: one that falls into the next, and a `default`. */
int32_t empty_case(int32_t v)
    _ensures(v == 1 ==> return == 1)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && (v == 1 ==> r == 1))
    {
    case 1: {}
    case 2: r = 1; break;
    default: break;
    }
    return r;
}

int32_t empty_default(int32_t v)
    _ensures(v == 1 ==> return == 1)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && (v == 1 ==> r == 1))
    {
    case 1: r = 1; break;
    default: {}
    }
    return r;
}

/* Must fail: the empty case 1 runs case 2. */
int32_t empty_case_bad(int32_t v)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && (v == 1 ==> r == 0))
    {
    case 1: {}
    case 2: r = 1; break;
    default: break;
    }
    return r;
}

/* Cases written as blocks, each with a local of the same name. */
int32_t blocks(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: {
        int32_t t = -1;
        r = t;
    }
    case 2: {
        int32_t t = a;
        r = t;
        break;
    }
    default: r = 0; break;
    }
    return r;
}

/* Must fail: case 2's block adds to the -1 that case 1's block leaves. */
int32_t blocks_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: {
        int32_t t = -1;
        r = t;
    }
    case 2: {
        int32_t t = a;
        r = r + t;
        break;
    }
    default: r = 0; break;
    }
    return r;
}

/* Objects other than locals, written by a case that falls through. */
struct point {
    int32_t x;
    int32_t y;
};

int32_t counter;

void objects(int32_t v, int32_t a, _out int32_t *o, struct point *p,
             _array int32_t *arr)
    _requires(0 <= a && a <= 100 && arr._length == 4)
    _ensures(*o >= 0 && p->x >= 0 && arr[2] >= 0 && counter >= 0)
{
    *o = 0;
    switch (v)
        _ensures(_live(*o) && *o >= 0 && p->x >= 0)
        _ensures(arr._length == 4 && arr[2] >= 0 && counter >= 0)
    {
    case 1: *o = -1; p->x = -1; arr[2] = -1; counter = -1;
    case 2: *o = a; p->x = a; arr[2] = a; counter = a; break;
    default: p->x = 1; arr[2] = 1; counter = 1; break;
    }
}

/* Must fail: case 2 does not write the global, which case 1 made -1. */
void objects_bad(int32_t v, int32_t a, _out int32_t *o, struct point *p,
                 _array int32_t *arr)
    _requires(0 <= a && a <= 100 && arr._length == 4)
{
    *o = 0;
    switch (v)
        _ensures(_live(*o) && *o >= 0 && p->x >= 0)
        _ensures(arr._length == 4 && arr[2] >= 0 && counter >= 0)
    {
    case 1: *o = -1; p->x = -1; arr[2] = -1; counter = -1;
    case 2: *o = a; p->x = a; arr[2] = a; break;
    default: p->x = 1; arr[2] = 1; counter = 1; break;
    }
}

/* Must fail: case 2 does not write the array element. */
void objects_elem_bad(int32_t v, int32_t a, _out int32_t *o, struct point *p,
                      _array int32_t *arr)
    _requires(0 <= a && a <= 100 && arr._length == 4)
{
    *o = 0;
    switch (v)
        _ensures(_live(*o) && *o >= 0 && p->x >= 0)
        _ensures(arr._length == 4 && arr[2] >= 0)
    {
    case 1: *o = -1; p->x = -1; arr[2] = -1;
    case 2: *o = a; p->x = a; break;
    default: p->x = 1; arr[2] = 1; break;
    }
}

/* A switch in a case that falls through, itself with a case that falls
   through. */
int32_t nested(int32_t v, int32_t w, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= 0)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
        switch (w)
            _ensures(_live(r) && -5 <= r && r <= 0)
        {
        case 1: r = -5;
        case 2: r = r + 1; break;
        default: r = 0; break;
        }
    case 2: r = r + 5 + a; break;
    default: r = 0; break;
    }
    return r;
}

/* Must fail: the inner switch's clause is false after its case 1. */
int32_t nested_bad(int32_t v, int32_t w, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = -1;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
        switch (w)
            _ensures(_live(r) && r < 0)
        {
        case 1: r = -5;
        case 2: r = r + 5; break;
        default: r = -1; break;
        }
    case 2: r = a; break;
    default: r = 0; break;
    }
    return r;
}

/* In a loop: each iteration's switch starts from the invariant. */
int32_t in_loop(int32_t n)
    _requires(0 <= n && n <= 10)
    _ensures(return >= 0)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && 0 <= i && i <= n && 0 <= r && r <= 2 * i)
    {
        switch (i % 3)
            _ensures(_live(r) && 0 <= r && r <= 2 * i + 2)
        {
        case 0: r = -1;
        case 1: r = r + 1;
        case 2: r = r + 1; break;
        }
    }
    return r;
}

/* Must fail: case 0 falls through to set `r` to 1, not 0. */
int32_t in_loop_bad(int32_t n)
    _requires(0 <= n && n <= 10)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && 0 <= i && i <= n && 0 <= r && r <= 2 * i)
    {
        switch (i % 3)
            _ensures(_live(r) && (i % 3 == 0 ==> r == 0))
        {
        case 0: r = -1;
        case 1: r = r + 1;
        case 2: r = r + 1; break;
        }
    }
    return r;
}

/* A case that ends in `continue` leaves the switch: the switch keeps one
   `if` per case, and the clause holds before it. */
int32_t skip_three(int32_t n)
    _requires(0 <= n && n <= 10)
    _ensures(0 <= return && return <= 10)
{
    int32_t r = 0;
    int32_t i = 0;
    while (i < n)
        _invariant(_live(r) && _live(i) && 0 <= i && i <= n && 0 <= r && r <= i)
    {
        i = i + 1;
        switch (i)
            _ensures(_live(r) && 0 <= r && r <= i)
        {
        case 3: continue;
        default: r = i; break;
        }
    }
    return r;
}

/* With a label in it, a switch whose case falls through keeps one `if` per
   case, and the clause has to hold before the switch and between the
   cases, as it does here. */
int32_t with_label(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 3;
    case 2:
        if (a == 5)
            goto inner;
        r = a;
    inner: _ensures(_live(r) && r >= 0)
        r = r / 2;
        return r;
    default: r = 0; break;
    }
    return r;
}

/* Must fail: case 2 returns a negative value. */
int32_t with_label_bad(int32_t v, int32_t a)
    _requires(a >= 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 3;
    case 2:
        if (a == 5)
            goto inner;
        r = a;
    inner: _ensures(_live(r))
        r = -a - 1;
        return r;
    default: r = 0; break;
    }
    return r;
}
