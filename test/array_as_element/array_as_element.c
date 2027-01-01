/* #723: an array passed to a parameter that owns a single object lends its
   first element, and `b + i` lends element `i`; the others keep their
   values. */
#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

struct two { int32_t n; int32_t m; };

void set(int32_t *p) _ensures(*p == 1) { *p = 1; }
int32_t get(const int32_t *p) _ensures(return == *p) { return *p; }
void init(_out int32_t *p) _ensures(*p == 1) { *p = 1; }
void set_n(struct two *p) _ensures(p->n == 1 && p->m == _old(p->m)) { p->n = 1; }

void param(_array int32_t *b)
    _requires(b._length == 4)
    _ensures(b._length == 4 && b[0] == 1 && b[1] == _old(b[1]))
{
    set(b);
}

int32_t local(void)
    _ensures(return == 7)
{
    int32_t b[4] = {0, 7};
    set(b);
    _assert(b[0] == 1 && b[1] == 7);
    return b[1];
}

int32_t const_param(_array const int32_t *b)
    _requires(b._length == 4)
    _ensures(return == b[0])
{
    return get(b);
}

void offset(_array int32_t *b, uint32_t i)
    _requires(b._length == 4 && i < 3)
    _ensures(b[i] == 1 && b[3] == 1)
{
    set(b + i);
    set(3 + b);
}

int32_t out_local(void)
    _ensures(return == 1)
{
    int32_t b[4];
    init(b);
    return b[0];
}

void out_param(_array int32_t *b)
    _requires(b._length == 4)
    _ensures(b[0] == 1 && b[2] == _old(b[2]))
{
    init(&*b);
}

void out_block(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    init(b);
    init(b + 1);
    _assert(b[0] == 1 && b[1] == 1);
    free(b);
}

void structs(_array struct two *b)
    _requires(b._length == 4)
    _ensures(b[0].n == 1 && b[0].m == _old(b[0].m) && b[1].n == _old(b[1].n))
{
    set_n(b);
    set_n(b + 2);
}

void alias(_array int32_t *b)
    _requires(b._length == 4)
    _ensures(b[0] == 1)
{
    int32_t *q = b;
    set(q);
}

void walked(_array int32_t *b)
    _requires(b._length == 4)
    _ensures(b[1] == 1 && b[0] == _old(b[0]))
{
    int32_t *q = b;
    q++;
    set(q);
}

typedef int32_t (*get_fn)(const int32_t *p);

int32_t indirect(void)
    _ensures(return == 3)
{
    get_fn h = get;
    int32_t b[2] = {3};
    return h(b);
}

static int32_t g[4];
static const int32_t k[2] = {5, 6};

void global(void)
    _ensures(g[0] == 1 && g[1] == _old(g[1]))
{
    set(g);
}

int32_t const_global(void)
    _ensures(return == 5)
{
    return get(k);
}

/* A global array passed whole, in a file that never stores through it. */
void fill(_array int32_t *p)
    _requires(p._length == 4)
    _ensures(p._length == 4 && p[0] == 1);

static int32_t w[4];

void global_whole(void)
    _ensures(w[0] == 1)
{
    fill(w);
}

void each(_array int32_t *b, size_t n)
    _requires(b._length == n)
    _ensures(_forall(size_t j, j < n ==> b[j] == 1))
{
    for (size_t i = 0; i < n; i++)
        _invariant(_live(i) && i <= n && b._length == n && _live(*b))
        _invariant(_forall(size_t j, j < i ==> b[j] == 1))
    {
        set(b + i);
    }
}

void set_by_bytes(_array int32_t *b)
    _requires(b._length == 8 && b[4] == 7)
    _ensures(b[1] == 1 && b[4] == 7)
{
    set((int32_t *)((char *)b + sizeof(int32_t)));
}
