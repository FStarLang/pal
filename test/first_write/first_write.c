#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* #620: a local first written in a loop that runs at least once is written
   after it. #621: a store through a member of an `_out` union makes that
   member live. */

int get(void);

int retry(void)
{
    int status;
    do {
        status = get();
    } while (status == 1);
    return status;
}

int poll(void)
{
    int status;
    while (1) {
        status = get();
        if (status != 1)
            break;
    }
    return status;
}

int early(void)
{
    int s;
    int r;
    while (1) {
        if (get() < 0)
            return -1;
        s = get();
        if (s != 1)
            break;
    }
    r = s;
    return r;
}

/* An inner loop that reads the local. */
int nested(void)
{
    int s;
    do {
        s = get();
        while (s > 5)
            s = s - 1;
    } while (s == 1);
    return s;
}

/* Written on one path only: storage throughout, as before. */
int scratch(void)
{
    int s;
    int r = 0;
    while (1) {
        if (get() == 0) {
            s = 1;
            r = s;
        }
        if (get() == 1)
            break;
    }
    return r;
}

/* A `continue` in a `switch` leaves the iteration with `s` unwritten. */
int switch_continue(int k)
{
    int s;
    int r = 0;
    while (1) {
        switch (get())
            _ensures(_live(r))
        {
        case 0:
            if (k)
                continue;
            break;
        case 1:
            r = 1;
            break;
        default:
            break;
        }
        s = get();
        r = s;
        if (r != 1)
            break;
    }
    return r;
}

float getf(void);

/* No value to stand for an unwritten `float`: storage, as before. */
int float_scratch(void)
{
    float f;
    while (1) {
        f = getf();
        if (get() == 1)
            break;
    }
    return 0;
}

/* Only a loop `_requires` or an ownership clause keeps the loop as it was. */
int with_ensures(int n)
    _requires(n >= 0)
    _ensures(return == n || return == -1)
{
    int s;
    int i = 0;
    int done = 0;
    while (1)
        _invariant(i >= 0 && i <= n)
        _ensures(i == n || done == 1)
    {
        s = get();
        if (i == n)
            break;
        if (s == 0) {
            done = 1;
            break;
        }
        i = i + 1;
    }
    if (done == 1)
        return -1;
    return i;
}

int with_requires(int n)
    _requires(n >= 0)
{
    int s;
    int i = 0;
    while (1)
        _requires(i >= 0 && i <= n)
    {
        s = get();
        if (s == 0 || i == n)
            break;
        i = i + 1;
    }
    return i;
}

uint32_t getu(void);

uint32_t owned(uint32_t n)
{
    uint32_t s;
    uint32_t i = 0;
    while (1)
        _invariant(i <= n)
        _invariant(_inline_pulse(
            Pulse.Lib.C.Palow.Scalar.uint32_t_pts_to_uninit $&(s)))
    {
        s = getu();
        if (s == 0 || i == n)
            break;
        i = i + 1;
    }
    return i;
}

/* The clause must hold for the value written, not just on entry. */
int zero_claim_bad(void)
    _ensures(return == 0)
{
    int s;
    while (1)
        _invariant(s == 0)
    {
        s = get();
        break;
    }
    return s;
}

struct P {
    uint32_t a;
    uint32_t b;
};

union U {
    struct P p;
    uint64_t w;
};

void init_p(_out struct P *p)
    _ensures(p->a == 1 && p->b == 2);

void set_w(_out union U *u)
    _ensures(u->w._active && u->w == 0)
{
    u->w = 0;
}

void set_p(_out union U *u)
    _ensures(u->p._active && u->p.b == 2)
{
    u->p.a = 1;
    u->p.b = 2;
}

void set_p_call(_out union U *u)
    _ensures(u->p._active && u->p.b == 2)
{
    init_p(&u->p);
}

void whole_in_loop(_out union U *u, int n)
{
    *u = (union U){ .w = 0 };
    while (n > 0) {
        *u = (union U){ .w = (uint64_t)n };
        n = n - 1;
    }
}

void nullable_whole_in_loop(_nullable _out union U *u, int n)
{
    if (u == NULL)
        return;
    *u = (union U){ .w = 0 };
    while (n > 0) {
        *u = (union U){ .w = (uint64_t)n };
        n = n - 1;
    }
}

void wrong_member_bad(_out union U *u)
    _ensures(u->p._active)
{
    u->w = 0;
}

union B {
    uint8_t b[4];
    uint32_t w;
};

/* An array member of an `_out` union: stored whole, then by element. */
void set_elem_after_whole(_out union B *u)
    _ensures(u->b._active && u->b[0] == 2)
{
    *u = (union B){ .b = { 1, 0, 0, 0 } };
    u->b[0] = 2;
}
