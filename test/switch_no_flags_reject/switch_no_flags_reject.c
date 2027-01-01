#include "pal.h"
#include <stdint.h>

/* `_old` of a local is refused in a body: it used to mean the local's
   current value (#616). */

int32_t in_switch(int32_t x)
    _requires(0 <= x && x <= 100)
{
    int32_t t = x;
    switch (x)
        _ensures(_live(t) && t == _old(t) + 1)
    {
    case 1: t = t + 1; break;
    default: t = t + 1; break;
    }
    return t;
}

int32_t in_invariant(int32_t x)
    _requires(0 <= x && x <= 100)
{
    int32_t t = x;
    while (t < 100)
        _invariant(_live(t) && t <= 100 && t == _old(t))
    {
        t = t + 1;
    }
    return t;
}

int32_t in_label(int32_t x)
    _requires(0 <= x && x <= 100)
{
    int32_t t = x;
    if (x == 1) {
        t = t + 1;
        goto out;
    }
out: _ensures(t == _old(t))
    return t;
}

int32_t in_inline(int32_t x)
    _requires(0 <= x && x <= 100)
{
    int32_t t = x;
    while (t < 100)
        _invariant(_live(t) && t <= 100)
        _invariant((bool) _inline_pulse(Int32.v $(t) == Int32.v $(_old(t))))
    {
        t = t + 1;
    }
    return t;
}

/* A case range is refused: it was read as its first value. */
int32_t range(int32_t x)
{
    int32_t r = 0;
    switch (x) {
    case 1 ... 5: r = 1; break;
    case 7: r = 7; break;
    default: r = 0; break;
    }
    return r;
}

/* A `_let` has no entry state: `_old(v)` read as `v`. */
_let(int32_t prevv(int32_t v), _old(v))

int32_t in_let(int32_t x)
    _requires(0 <= x && x <= 100)
{
    int32_t t = x;
    while (t < 100)
        _invariant(_live(t) && t <= 100 && t == prevv(t))
    {
        t = t + 1;
    }
    return t;
}

/* The same through a `_letimpure`, whose body is read at the argument. */
_letimpure(int32_t li(int32_t v), _old(v))

int32_t in_letimpure(int32_t x)
    _requires(0 <= x && x <= 100)
{
    int32_t t = x;
    while (t < 100)
        _invariant(_live(t) && t <= 100 && t == li(t))
    {
        t = t + 1;
    }
    return t;
}

/* Many cases and a `default` still translate. */
#define C(k) case k: r = k; break;
int32_t many_groups(int32_t x)
{
    int32_t r = 0;
    switch (x) {
    C(1) C(2) C(3) C(4) C(5) C(6) C(7) C(8)
    C(9) C(10) C(11) C(12) C(13) C(14) C(15) C(16)
    C(17) C(18) C(19) C(20) C(21) C(22) C(23) C(24)
    C(25) C(26) C(27) C(28) C(29) C(30) C(31) C(32)
    C(33) C(34) C(35) C(36) C(37) C(38) C(39) C(40)
    C(41) C(42) C(43) C(44) C(45) C(46) C(47) C(48)
    C(49) C(50) C(51) C(52) C(53) C(54) C(55) C(56)
    C(57) C(58) C(59) C(60) C(61) C(62) C(63) C(64)
    default: r = 0; break;
    }
    return r;
}

/* A switch whose case that another falls into holds a switch keeps one `if`
   per case. Copied into the arm of the case that falls into it, each level
   of this nest would double the output, and it would not translate in
   hours. */
#define NEST(inner)              \
    switch (x)                   \
        _ensures(_live(r))       \
    {                            \
    case 1: r = 1;               \
    case 2: inner break;         \
    default: break;              \
    }
#define NEST4(inner) NEST(NEST(NEST(NEST(inner))))
int32_t nested_fall_through(int32_t x)
{
    int32_t r = 0;
    NEST4(NEST4(NEST4(NEST4(NEST(r = 2;)))))
    return r;
}
