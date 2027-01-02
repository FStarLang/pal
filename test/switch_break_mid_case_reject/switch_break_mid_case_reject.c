#include "pal.h"
#include <stdint.h>

/* A `break` out of a switch is refused where more of the same statement
 * follows it: in a statement expression whose value is used, in the left
 * operand of a comma, and in a `for` initializer. */

int32_t in_initializer(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        int32_t t = ({ if (a == 0) break; r = 2; 5; });
        r = r + t;
        break;
    default:
        break;
    }
    return r;
}

int32_t in_comma(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        (void)(({ if (a == 0) break; }), r = 2);
        r = r + 10;
        break;
    default:
        break;
    }
    return r;
}

/* The `break` leaves the switch, which is lowered with flags for it alone. */
int32_t in_for_init(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        for (({ if (a == 0) break; }); 0;)
            _invariant(_live(r) && r == 1)
        {
        }
        r = 2;
        break;
    default:
        break;
    }
    return r;
}

int32_t in_for_decl(int32_t v, int32_t a)
    _ensures(v == 1 && a == 0 ==> return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 1;
        for (int32_t i = ({ if (a == 0) break; 0; }); i < 0; i++)
            _invariant(_live(r) && r == 1)
        {
        }
        r = 2;
        break;
    default:
        break;
    }
    return r;
}

/* A local without an initializer, declared between two `break`s, is not
 * declared ahead of the switch with a value: reading it before it is
 * written is still refused. */
int32_t read_uninit(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a == 3 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        if (a == 1) { if (b == 1) break; }
        int32_t u;
        if (a == 2) { if (b == 2) break; }
        r = u;
        break;
    default:
        break;
    }
    return r;
}

/* Nor is one that another case uses, where it is not in scope as a local of
 * its own case. */
int32_t other_case(int32_t v, int32_t a, int32_t b)
    _ensures(v == 2 ==> return == 0)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        if (a == 1) { if (b == 1) break; }
        int32_t t = 5;
        if (a == 2) { if (b == 2) break; }
        r = t;
    case 2:
        r = t;
        break;
    default:
        break;
    }
    return r;
}

/* Nor is one whose initializer reads it, with two `break`s after it that
 * start parts, or one that folds. */
int32_t self_init(int32_t v, int32_t a, int32_t b)
    _ensures(v == 1 && a != 1 && a != 2 ==> return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 7;
        int32_t t = t + 1;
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

int32_t self_init_fold(int32_t v, int32_t a)
    _ensures(v == 1 && a != 1 ==> return == 1)
{
    int32_t r = 0;
    switch (v) {
    case 1:
        r = 7;
        int32_t t = t + 1;
        if (a == 1) break;
        r = t;
        break;
    default:
        break;
    }
    return r;
}
