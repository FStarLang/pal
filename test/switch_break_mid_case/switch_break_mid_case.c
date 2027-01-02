#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

void bump(int32_t *p) _requires(*p < 100) _ensures(*p == _old(*p) + 1);

/*
 * A `break` before the end of a case leaves the switch: the rest of the case
 * does not run, and neither do the cases after it.
 */

/* The issue's shape, and a second `break` in what follows the first. */
int32_t in_if(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
    _ensures(v == 1 && a != 0 ==> return == 2)
    _ensures(v == 2 && a == 0 ==> return == 1)
    _ensures(v == 2 && a == 1 ==> return == 2)
    _ensures(v == 2 && a != 0 && a != 1 ==> return == 3)
    _ensures(v != 1 && v != 2 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1: r = 1; if (a == 0) break; r = 2; break;
    case 2: r = 1; if (a == 0) break; r = 2; if (a == 1) break; r = 3; break;
    default: break;
    }
    return r;
}

/* Must fail: the rest of the case does not run after the `break` (#751). */
int32_t in_if_bad(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 2)
{
    int32_t r = 0;
    switch (v) {
    case 1: r = 1; if (a == 0) break; r = 2; break;
    case 2: r = 1; if (a == 0) break; r = 2; if (a == 1) break; r = 3; break;
    default: break;
    }
    return r;
}

/* Must fail: nor after the second. */
int32_t in_if_two_bad(int32_t v, int32_t a)
    _ensures(v == 2 && a == 1 ==> return == 3)
{
    int32_t r = 0;
    switch (v) {
    case 1: r = 1; if (a == 0) break; r = 2; break;
    case 2: r = 1; if (a == 0) break; r = 2; if (a == 1) break; r = 3; break;
    default: break;
    }
    return r;
}

/* Two `break`s in `if`s that do not end an arm, in one case: the statements
 * after each are a part of the case of their own, and the other cases and
 * the default keep what they establish. A local declared between the two is
 * declared ahead of the switch. */
int32_t dispatch(int32_t cmd, int32_t len, int32_t flag)
    _ensures(cmd == 1 && len > 0 && flag == 1 ==> return == 0)
    _ensures(cmd == 1 && len > 1 && flag == 2 ==> return == 1)
    _ensures(cmd == 1 && (len <= 0 || flag != 1) && (len <= 1 || flag != 2) ==>
             return == 2)
    _ensures(cmd == 2 ==> return == 5)
    _ensures(cmd != 1 && cmd != 2 ==> return == -1)
{
    int32_t r = -1;
    switch (cmd) {
    case 1:
        r = 0;
        if (len > 0) { if (flag == 1) break; }
        int32_t step = 1;
        r = r + step;
        if (len > 1) { if (flag == 2) break; }
        r = r + step;
        break;
    case 2:
        r = 5;
        break;
    default:
        break;
    }
    return r;
}

struct pair {
    int32_t x, y;
};

/* A local that is not a scalar, declared between the two and used after the
 * second: the rest of the case after it is in its part. */
int32_t decl_nested(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a == 1 && b == 1 ==> return == 1)
    _ensures(v == 1 && a == 2 && b == 2 ==> return == 2)
    _ensures(v == 1 && !(a == 1 && b == 1) && !(a == 2 && b == 2) ==>
             return == 4)
    _ensures(v != 1 ==> return == 1)
{
    int32_t r = 1;
    switch (v) {
    case 1:
        if (a == 1) { if (b == 1) break; }
        struct pair t = {r + 1, 2};
        r = t.x;
        if (a == 2) { if (b == 2) break; }
        r = t.x + t.y;
        break;
    default:
        break;
    }
    return r;
}

/* Four of them, and a local declared after the first and used after the
 * last. */
int32_t many(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a == 3 && b == 3 ==> return == 2)
    _ensures(v != 1 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        if (a == 1) { if (b == 1) break; }
        int32_t t = r + 1;
        r = r + t;
        if (a == 2) { if (b == 2) break; }
        r = r + t;
        if (a == 3) { if (b == 3) break; }
        r = r + t;
        if (a == 4) { if (b == 4) break; }
        r = r + t;
        break;
    default:
        break;
    }
    return r;
}

/* A local of the case with the name of one declared before it in the case,
 * in a block, a statement expression, a `do { } while (0)` or a `for`: the IR
 * splices those into the case, so the earlier one may still be in scope where
 * the later one's declaration assigns it, and the later one is not declared
 * ahead of the switch. */
int32_t block_same_name(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 5)
    _ensures(v != 1 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        { int32_t t = 1; r = t; }
        int32_t t = 5;
        if (a == 1) { if (b == 1) break; }
        r = t;
        if (a == 2) { if (b == 2) break; }
        r = t;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail. */
int32_t block_same_name_bad(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 0 || return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        { int32_t t = 1; r = t; }
        int32_t t = 5;
        if (a == 1) { if (b == 1) break; }
        r = t;
        if (a == 2) { if (b == 2) break; }
        r = t;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail. */
int32_t stmt_expr_same_name_bad(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        ({ int32_t t = 1; r = t; });
        int32_t t = 5;
        if (a == 1) { if (b == 1) break; }
        r = t;
        if (a == 2) { if (b == 2) break; }
        r = t;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail. */
int32_t dowhile_same_name_bad(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 0 || return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        do { int32_t t = 1; r = t; } while (0);
        int32_t t = 5;
        if (a == 1) { if (b == 1) break; }
        r = t;
        if (a == 2) { if (b == 2) break; }
        r = t;
        break;
    default:
        break;
    }
    return r;
}

int32_t loop_counter_ok(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 9)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        for (int32_t i = 0; i < 2; i++)
            _invariant(_live(r) && 0 <= i && i <= 2)
        {
            r = i;
        }
        int32_t i = 9;
        if (a == 1) { if (b == 1) break; }
        r = i;
        if (a == 2) { if (b == 2) break; }
        r = i;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail. */
int32_t loop_counter_bad(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 3)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        for (int32_t i = 0; i < 2; i++)
            _invariant(_live(r) && 0 <= i && i <= 2)
        {
            r = i;
        }
        int32_t i = 9;
        if (a == 1) { if (b == 1) break; }
        r = i;
        if (a == 2) { if (b == 2) break; }
        r = i;
        break;
    default:
        break;
    }
    return r;
}

/* A do-while flag is a local of the case as well. */
int32_t dw_simple(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 1)
{
    int32_t r = 0;
    int32_t i = 0;
    switch (v) {
    case 1:
        do
            _do_while_first(t)
            _invariant(_live(i) && _live(t) && 0 <= i && i <= 3)
            _invariant(t ==> i == 0)
        {
            i = i + 1;
        } while (i < 3);
        bool t = true;
        if (a == 1) { if (b == 1) break; }
        r = t ? 1 : 2;
        if (a == 2) { if (b == 2) break; }
        r = t ? 1 : 2;
        break;
    default:
        break;
    }
    return r;
}

/* Three of them in a case with a `return`: the tests of the flag are in the
 * case's arm, one after the other. */
int32_t in_arm(int32_t cmd, int32_t len, int32_t flag)
    _ensures(cmd == 1 && len < 0 ==> return == -2)
    _ensures(cmd == 1 && len > 0 && flag == 1 ==> return == 0)
    _ensures(cmd == 2 ==> return == 5)
    _ensures(cmd != 1 && cmd != 2 ==> return == -1)
{
    int32_t r = -1;
    switch (cmd) {
    case 1:
        if (len < 0)
            return -2;
        r = 0;
        if (len > 0) { if (flag == 1) break; }
        r = r + 1;
        if (len > 1) { if (flag == 2) break; }
        r = r + 1;
        if (len > 2) { if (flag == 3) break; }
        r = r + 1;
        break;
    case 2:
        r = 5;
        break;
    default:
        break;
    }
    return r;
}

/* There, a declaration used after the second `break` puts the second test
 * under the first. */
int32_t decl_in_arm(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a == 9 ==> return == 9)
    _ensures(v == 1 && a == 1 && b == 1 ==> return == 1)
    _ensures(v == 1 && a == 2 && b == 2 ==> return == 2)
    _ensures(v == 1 && a != 9 && !(a == 1 && b == 1) && !(a == 2 && b == 2) ==>
             return == 4)
{
    int32_t r = 1;
    switch (v) {
    case 1:
        if (a == 9)
            return 9;
        if (a == 1) { if (b == 1) break; }
        int32_t t = r + 1;
        r = t;
        if (a == 2) { if (b == 2) break; }
        r = t + 2;
        break;
    default:
        break;
    }
    return r;
}

/* An `if` whose arm that goes on also breaks (case 1), and one neither arm
 * of which ends in a jump (case 2): what follows is under a test of the
 * flag, not in an arm. */
int32_t arms(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a == 0 ==> return == 0)
    _ensures(v == 1 && a != 0 && b == 0 ==> return == 0)
    _ensures(v == 1 && a != 0 && b != 0 ==> return == 15)
    _ensures(v == 2 && a == 0 ==> return == 12)
    _ensures(v == 2 && a != 0 && b == 0 ==> return == 0)
    _ensures(v == 2 && a != 0 && b != 0 ==> return == 13)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        if (a == 0) break; else { if (b == 0) break; r = 5; }
        r = r + 10;
        break;
    case 2:
        if (a == 0) { r = 2; } else { if (b == 0) break; r = 3; }
        r = r + 10;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail: the `break` in the arm that goes on skips what follows. */
int32_t arms_on_bad(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 0 && b == 0 ==> return == 10)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        if (a == 0) break; else { if (b == 0) break; r = 5; }
        r = r + 10;
        break;
    case 2:
        if (a == 0) { r = 2; } else { if (b == 0) break; r = 3; }
        r = r + 10;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail: what follows runs after either arm. */
int32_t arms_neither_bad(int32_t v, int32_t a, int32_t b)
    _ensures(v == 2 && a != 0 && b != 0 ==> return == 3)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        if (a == 0) break; else { if (b == 0) break; r = 5; }
        r = r + 10;
        break;
    case 2:
        if (a == 0) { r = 2; } else { if (b == 0) break; r = 3; }
        r = r + 10;
        break;
    default:
        break;
    }
    return r;
}

/* A `break` two blocks deep: the rest of each block is skipped, and so is
 * the rest of the case. */
int32_t in_block(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
    _ensures(v == 1 && a != 0 ==> return == 112)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        {
            r = 1;
            {
                if (a == 0)
                    break;
                r = r + 1;
            }
            r = r + 10;
        }
        r = r + 100;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail: neither the inner block's rest, nor the outer ones, run. */
int32_t in_block_bad(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> (return == 12 || return == 112))
{
    int32_t r = 0;
    switch (v) {
    case 1:
        {
            r = 1;
            {
                if (a == 0)
                    break;
                r = r + 1;
            }
            r = r + 10;
        }
        r = r + 100;
        break;
    default:
        break;
    }
    return r;
}

/* A case written as a block that falls through into the next case. */
int32_t block_case(int32_t v, int32_t a)
    _ensures(v == 2 && a == 0 ==> return == 2)
    _ensures(v == 2 && a != 0 ==> return == 7)
    _ensures(v == 3 ==> return == 4)
{
    int32_t r = 0;
    switch (v) {
    case 2: {
        r = 2;
        if (a == 0)
            break;
        r = 3;
    }
    case 3:
        r = r + 4;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail. */
int32_t block_case_bad(int32_t v, int32_t a)
    _ensures(v == 2 && a == 0 ==> return == 3)
{
    int32_t r = 0;
    switch (v) {
    case 2: {
        r = 2;
        if (a == 0)
            break;
        r = 3;
    }
    case 3:
        r = r + 4;
        break;
    default:
        break;
    }
    return r;
}

/* Locals whose address is taken, declared before and after the `break`,
 * in a block and directly in the switch's body. */
int32_t scoped(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 0)
    _ensures(v == 1 && a != 0 ==> return == 5)
    _ensures(v == 2 && a == 0 ==> return == 0)
    _ensures(v == 2 && a != 0 ==> return == 8)
{
    int32_t r = 0;
    switch (v) {
    case 1: {
        int32_t t = 1;
        bump(&t);
        if (a == 0)
            break;
        int32_t u = 4;
        bump(&u);
        _assert(t == 2 && u == 5);
        r = 5;
        break;
    }
    case 2:
        if (a == 0)
            break;
        int32_t k = 7;
        bump(&k);
        _assert(k == 8);
        r = 8;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail. */
int32_t scoped_bad(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 5)
{
    int32_t r = 0;
    switch (v) {
    case 1: {
        int32_t t = 1;
        bump(&t);
        if (a == 0)
            break;
        int32_t u = 4;
        bump(&u);
        _assert(t == 2 && u == 5);
        r = 5;
        break;
    }
    default:
        break;
    }
    return r;
}

/* The first `break` leaves the `do { } while (0)`, not the switch: the rest
 * of the case runs up to the second. */
int32_t do_while_zero(int32_t v, int32_t a)
    _ensures(v == 1 && a == 1 ==> return == 10)
    _ensures(v == 1 && a != 1 ==> return == 20)
    _ensures(v != 1 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        do {
            if (a == 0)
                break;
            r = 2;
        } while (0);
        r = 10;
        if (a == 1)
            break;
        r = 20;
        break;
    default:
        break;
    }
    return r;
}

/* A switch `_ensures`: each case's join sees only the paths that reach it,
 * a case that may `return` after the `break` has no join, and the tests of
 * the flag nest. */
int32_t with_ensures(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
        r = 1;
        if (a == 0)
            break;
        r = a - 1;
        break;
    case 2:
        r = a;
        if (a == 5)
            break;
        if (a == 6)
            return 0;
        r = a + 1;
        break;
    case 3:
        r = 1;
        if (a > 10) { if (a < 20) break; }
        r = 2;
        if (a > 30) { if (a < 40) break; }
        r = 3;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail: with `a == 0` the case breaks with `r == -1`. */
int32_t with_ensures_bad(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
        r = -1;
        if (a == 0)
            break;
        r = a;
        break;
    case 2:
        r = a;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail: with `30 < a < 40` the case breaks with `r == -1`. */
int32_t with_ensures_nested_bad(int32_t v, int32_t a)
    _requires(0 <= a && a <= 100)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r) && r >= 0)
    {
    case 3:
        r = 1;
        if (a > 10) { if (a < 20) break; }
        r = -1;
        if (a > 30) { if (a < 40) break; }
        r = 3;
        break;
    default:
        break;
    }
    return r;
}

/* After the `break`: a `return`, a `goto` out of the switch, and a `goto`
 * to a label later in the case. */
int32_t leaves(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
    _ensures(v == 1 && a == 1 ==> return == 7)
    _ensures(v == 1 && a == 2 ==> return == 40)
    _ensures(v == 1 && a == 3 ==> return == 22)
    _ensures(v == 1 && (a < 0 || a > 3) ==> return == 23)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        if (a == 0)
            break;
        if (a == 1)
            return 7;
        if (a == 2)
            goto out;
        r = 2;
        if (a == 3)
            goto skip;
        r = 3;
    skip:
        r = r + 20;
        break;
    default:
        break;
    }
    return r;
out:
    return 40;
}

/* Must fail: the code after the label runs only if the case did not break,
 * which it did. */
int32_t leaves_bad(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> (return == 21 || return == 23))
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        if (a == 0)
            break;
        if (a == 1)
            return 7;
        if (a == 2)
            goto out;
        r = 2;
        if (a == 3)
            goto skip;
        r = 3;
    skip:
        r = r + 20;
        break;
    default:
        break;
    }
    return r;
out:
    return 40;
}

/* A `goto` from before the `break` to a label after it. */
int32_t goto_past(int32_t v, int32_t a)
    _ensures(v == 1 && a == 5 ==> return == 2)
    _ensures(v == 1 && a == 0 ==> return == 1)
    _ensures(v == 1 && a != 0 && a != 5 ==> return == 3)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        if (a == 5)
            goto skip;
        if (a == 0)
            break;
        r = 2;
    skip:
        r = r + 1;
        break;
    default:
        break;
    }
    return r;
}

/* Must fail: the code after the label runs only if the case did not break. */
int32_t goto_past_bad(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> (return == 2 || return == 3))
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        if (a == 5)
            goto skip;
        if (a == 0)
            break;
        r = 2;
    skip:
        r = r + 1;
        break;
    default:
        break;
    }
    return r;
}

/* In a loop: a `break` in the middle of a case goes on after the switch, a
 * `continue` with the next iteration. */
int32_t loop_continue(int32_t n, int32_t a)
    _requires(0 <= n && n <= 100)
    _ensures(a == 1 ==> return == n)
    _ensures(a == 2 ==> return == 2 * n)
    _ensures(a != 1 && a != 2 ==> return == 0)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && 0 <= i && i <= n)
        _invariant(a == 1 ==> r == i)
        _invariant(a == 2 ==> r == 2 * i)
        _invariant(a != 1 && a != 2 ==> r == 0)
    {
        switch (a) {
        case 1:
        case 2:
            if (a == 1)
                break;
            if (a == 2) {
                r = r + 2;
                continue;
            }
            r = r + 50;
            break;
        default:
            continue;
        }
        r = r + 1;
    }
    return r;
}
