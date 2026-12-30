#include "pal.h"
#include <stdint.h>

/* A local may have the name of a global: from its declaration to the end of
 * its block the name is the local, elsewhere it is the global. */
int32_t g;
enum { E = 4 };

int32_t arm(int32_t c)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && g == 1 && return == (c == 2 ? 8 : 1))
{
    if (c != 0) {
        int32_t g = 7;
        if (c == 2)
            return g + 1;
        g = g + 1;
    }
    return g;
}

/* #669: the code after the `if` is translated in its arm too. */
int32_t arm_bad(int32_t c)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && (return == 8 || c == 0))
{
    if (c != 0) {
        int32_t g = 7;
        if (c == 2)
            return 8;
        g = g + 1;
    }
    return g;
}

int32_t pointer(void)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && g == 3 && return == 8)
{
    int32_t *pg = &g;
    int32_t g = 7;
    *pg = *pg + 2;
    _assert(g == 7);
    return *pg + 5;
}

/* #670: `*pg` is the global. */
int32_t pointer_bad(void)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && return == 7)
{
    int32_t *pg = &g;
    int32_t g = 7;
    return *pg;
}

/* Where each annotation stands decides what it names. */
int32_t block(void)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && g == 5 && return == 8)
{
    int32_t r = 0;
    {
        int32_t a = ({ _assert(g == 1); g; }), g = 7, E = 9;
        _assert(g == 7 && E == 9);
        _assert((bool) _inline_pulse($(g) = 7l));
        r = a + g;
    }
    _assert(g == 1 && E == 4);
    _assert((bool) _inline_pulse($(g) = 1l));
    g = 5;
    return r;
}

int32_t block_bad(void)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && return == 7)
{
    {
        int32_t g = 7;
        g = g + 0;
    }
    return g;
}

int32_t loops(void)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && g == 1 && return == 4)
{
    int32_t s = 0;
    for (int32_t g = 0; g < 3; g++)
        _invariant(_live(g) && _live(s) && s == g && g >= 0 && g <= 3)
    {
        s++;
    }
    return s + g;
}

int32_t label(int32_t c)
    _requires(_live(g) && g == 1)
    _ensures(_live(g) && return == 1)
{
    int32_t r = 0;
    if (c == 0) {
        int32_t g = 5;
        r = g;
        goto out;
    }
    if (c == 1)
        goto out;
    r = 2;
out: _ensures(g == 1)
    r = g;
    return r;
}

/* The same for a local of an enclosing block. */
int32_t outer_local(int32_t c)
    _ensures(return == (c == 0 ? 1 : c == 2 ? 8 : 2))
{
    int32_t x = 1;
    int32_t *p = &x;
    if (c != 0) {
        int32_t x = 7;
        *p = *p + 1;
        if (c == 2)
            return x + 1;
        x = 0;
    }
    return x;
}

/* The global is declared after the function. */
int32_t before_global(void)
    _ensures(return == 7)
{
    int32_t late = 7;
    int32_t *p = &late;
    return *p;
}
int32_t late;

/* A parameter hides a global in the contract as well, so none of these
 * functions reads, owns or writes the global that `set` writes. */
void set(void)
    _requires(_live(g))
    _ensures(_live(g) && g == 1)
{
    g = 1;
}

int32_t param(int32_t g)
    _requires(g < 100)
    _ensures(return == _old(g) + 1)
{
    int32_t *p = &g;
    g = g + 1;
    return *p;
}

int32_t param_bad(int32_t g)
    _requires(_live(g))
    _ensures(return == 1)
{
    return g;
}

void param_pointer(int32_t *g)
    _requires(_live(*g) && *g < 100)
    _ensures(_live(*g) && *g == _old(*g) + 1)
{
    *g = *g + 1;
    _assert((bool) _inline_pulse(var_g = $(g)));
}

int32_t param_array(_array int32_t *g)
    _requires(g._length == 3)
    _preserves_value(g._length)
    _ensures(return == 2 && g[1] == 2)
{
    g[1] = 2;
    return g[1];
}

struct s { int32_t f; };

int32_t param_struct(struct s g)
    _ensures(return == g.f)
{
    return g.f;
}

int32_t param_decl(int32_t g)
    _ensures(return == g);

/* The callers need nothing of the global, or keep what they know of it. */
int32_t param_caller(void)
    _ensures(return == 12)
{
    int32_t x = 3;
    param_pointer(&x);
    return x + param(2) + param_decl(5);
}

int32_t param_caller_global(void)
    _requires(_live(g))
    _ensures(_live(g) && g == 2 && return == 8)
{
    set();
    int32_t r = param(7);
    param_pointer(&g);
    return r;
}
