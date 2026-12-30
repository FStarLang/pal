// A function pointer that may have been overwritten since its last visible
// store has no known target (#668). Every postcondition here is false.

#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

typedef int32_t (*op_t)(int32_t);

int32_t inc(int32_t a) _requires(a < 100) _ensures(return == a + 1) { return a + 1; }
int32_t dec(int32_t a) _requires(a > -100) _ensures(return == a - 1) { return a - 1; }

static const op_t P_INC = inc;
static const op_t P_DEC = dec;

struct ops {
    op_t op;
    int32_t k;
};

struct cell {
    int32_t *buf;
};

void set_dec(op_t *pp) { *pp = P_DEC; }
void set_ops(struct ops *s) { s->op = P_DEC; }

int32_t set_ret(op_t *pp)
    _ensures(return == 1)
{
    *pp = P_DEC;
    return 1;
}

void clear_buf(int32_t **pp) { *pp = 0; }

int32_t by_callee(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    op_t fp = P_INC;
    set_dec(&fp);
    return fp(x);
}

int32_t field_by_callee(int32_t x)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    struct ops s;
    s.op = P_INC;
    s.k = 0;
    set_ops(&s);
    return s.op(x);
}

int32_t by_argument(void)
    _ensures(return == 2)
{
    op_t fp = P_INC;
    return fp(set_ret(&fp));
}

int32_t in_arm(int32_t x, int32_t c)
    _requires(x > -50 && x < 50)
    _ensures(return == x + 1)
{
    op_t fp = P_INC;
    int32_t k = c > 0 ? set_ret(&fp) : 1;
    return fp(x);
}

int32_t next_iteration(int32_t x, int32_t n)
    _requires(x > -50 && x < 50 && n >= 0 && n < 10)
    _ensures(return == x + 1)
{
    op_t fp = P_INC;
    int32_t r = x + 1;
    for (int32_t i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && r == x + 1)
    {
        r = fp(x);
        for (int32_t j = 0; j < n; j++)
            _invariant(j >= 0 && j <= n)
        {
            fp = P_DEC;
        }
    }
    return r;
}

int32_t no_iteration(int32_t x, int32_t n)
    _requires(x > -50 && x < 50 && n >= 0 && n < 10)
    _ensures(return == x + 1)
{
    op_t fp = P_DEC;
    for (int32_t i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n)
    {
        fp = P_INC;
    }
    return fp(x);
}

// Which block a field holds is remembered the same way.
void stale_block(void)
{
    int32_t *b = (int32_t *)malloc(sizeof(int32_t));
    if (!b)
        return;
    struct cell h;
    h.buf = b;
    clear_buf(&h.buf);
    free(h.buf);
}
