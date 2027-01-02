#include "pal.h"
#include <stdint.h>
#include "prelabel.h"

/*
 * A switch jumps to one of its labels, past anything before the first one
 * (C17 6.8.4.2p7). A declaration there declares its object without
 * initializing it, and no other statement there runs. An initializer, or a
 * statement that does something, is refused, rather than translated as if
 * it ran. See `switch_prelabel` for what is accepted there.
 */

struct pair {
    int32_t a;
    int32_t b;
};

int32_t bump(int32_t *p)
    _requires(*p < 100)
    _ensures(*p == _old(*p) + 1 && return == *p);

/* The issue's repro: `t` would be 5 in `default`. */
int32_t prelabel_bad(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
        _ensures(_live(r))
    {
        int32_t t = 5;
    case 1: r = 0;
    default: r = t;
    }
    return r;
}

/* `default` is the only label; a `const` local is no exception. */
int32_t only_default(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        const int32_t k = 5;
    default: r = k;
    }
    return r;
}

/* The second of two declarators. */
int32_t second(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t a, b = 1;
    case 1: a = 0; r = a + b; break;
    default: r = b; break;
    }
    return r;
}

/* A struct and an array, each with an initializer list. */
int32_t aggregates(int32_t v)
    _ensures(return == 3)
{
    int32_t r = 0;
    switch (v)
    {
        struct pair p = {1, 2};
        int32_t arr[2] = {0};
    case 1: r = p.a + p.b + arr[0]; break;
    default: r = 3; break;
    }
    return r;
}

/* An initializer that would call, and write `r`. */
int32_t with_call(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t t = bump(&r);
    case 1: t = 0; break;
    default: break;
    }
    return r;
}

/* The declaration comes from a header's macro. */
int32_t from_macro(int32_t v)
    _ensures(return == 0)
{
    int32_t r = 1;
    switch (v)
    {
        COUNTER(n);
    case 1: r = n; break;
    default: r = n; break;
    }
    return r;
}

/* Statements with an effect. */
int32_t assign(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        r = 5;
    case 1: break;
    default: break;
    }
    return r;
}

int32_t call(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        bump(&r);
    case 1: break;
    default: break;
    }
    return r;
}

int32_t block(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        { int32_t t = 5; r = t; }
    case 1: break;
    default: break;
    }
    return r;
}

/* A label of the same block, reached only from the block. */
int32_t goto_block(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        { if (v == 7) goto skip; r = 4; skip: r = 5; }
    case 1: break;
    default: break;
    }
    return r;
}

int32_t early_return(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        return 5;
    case 1: break;
    default: break;
    }
    return r;
}

/* No label at all: nothing in the body runs. */
int32_t no_label(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        r = 5;
    }
    return r;
}

/* The inner switch of a case, and a switch in a loop. */
int32_t inner(int32_t v, int32_t w)
    _ensures(return == 2)
{
    int32_t r = 0;
    switch (v)
    {
    case 1:
        switch (w)
        {
            int32_t t = 2;
        case 1: r = t; break;
        default: r = t; break;
        }
        break;
    default: r = 2; break;
    }
    return r;
}

int32_t in_loop(int32_t n)
    _requires(0 <= n && n <= 10)
    _ensures(return == 2 * n)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(r) && _live(i) && 0 <= i && i <= n && r == 2 * i)
    {
        switch (i)
        {
            r++;
        default: r++; break;
        }
    }
    return r;
}

/* A label of the switch inside a block. */
int32_t case_in_block(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        { case 1: r = 1; }
    default: r = 1; break;
    }
    return r;
}

/* Without an initializer, `t` must be written before it is read. */
int32_t read_first(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t t;
    case 1: t = 5;
    default: r = t;
    }
    return r;
}

int32_t use_header(int32_t v)
    _ensures(return == 1)
{
    return in_header(v);
}

/* With no label, a switch jumps past all of its body, the length of an
   array too; with a label, clang rejects jumping into the array's scope. */
int32_t vla_no_label(int32_t v, int32_t n)
    _requires(0 < n && n < 10)
    _ensures(return == n + 1)
{
    switch (v)
    {
        int32_t a[n++];
    }
    return n;
}

/* A jump may land before the first label: C returns 3 for v == 1, as the
   block runs on each `goto`. */
int32_t goto_prefix(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        { again: r = r + 1; }
    case 1: if (r < 3) goto again; break;
    default: r = 1; break;
    }
    return r;
}

/* A label on a declaration (C23): the initializer runs only on a `goto`. */
int32_t label_decl(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
    top: int32_t t = 5;
    case 1: t = 0; r = t; break;
    default: r = 5; break;
    }
    return r;
}

int32_t use_header_label(int32_t v)
    _ensures(return == 5)
{
    return label_in_header(v);
}

/* The labels of an inner switch are its own: this one never runs. */
int32_t inner_prefix(int32_t v, int32_t w)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        switch (w) { case 1: r = 5; break; default: r = 5; break; }
    case 1: break;
    default: break;
    }
    return r;
}
