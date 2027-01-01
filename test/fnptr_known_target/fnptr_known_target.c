// Calls and loops that cannot change a function pointer leave its target
// known, and a store after one that can makes it known again (#668).

#include "pal.h"
#include <stdint.h>

typedef int32_t (*op_t)(int32_t);

int32_t inc(int32_t a) _requires(a < 100) _ensures(return == a + 1) { return a + 1; }
int32_t dec(int32_t a) _requires(a > -100) _ensures(return == a - 1) { return a - 1; }

static const op_t P_INC = inc;
static const op_t P_DEC = dec;

struct ops {
    op_t op;
    int32_t k;
};

void set_dec(op_t *pp) { *pp = P_DEC; }
void look(const struct ops *s) { }
void set_int(int32_t *p) { *p = 3; }

int32_t const_callee(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    struct ops s;
    s.op = P_INC;
    s.k = 0;
    look(&s);
    set_int(&s.k);
    return s.op(x);
}

int32_t other_pointer(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    op_t fp = P_INC;
    op_t other = P_INC;
    set_dec(&other);
    return fp(x);
}

int32_t stored_again(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x - 1)
{
    op_t fp = P_INC;
    set_dec(&fp);
    fp = P_DEC;
    return fp(x);
}

int32_t loops(int32_t x, int32_t n)
    _requires(x > -50 && x < 50 && n >= 0 && n < 10)
    _ensures(return == x + 1)
{
    op_t fp = P_INC;
    op_t set = P_DEC;
    int32_t r = x + 1;
    for (int32_t i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && r == x + 1)
    {
        r = fp(x);
        set = P_INC;
        r = set(x);
        set = P_DEC;
    }
    return fp(x);
}
