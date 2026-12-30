#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

// A block is freed, read and written through any pointer known to hold its
// start, whichever local it was allocated into (#703).

struct cell
{
    int32_t *buf;
};

void alias_outlives_move(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *c = b;
    b++;
    c[1] = 4;
    int32_t x = c[1];
    _assert(x == 4);
    free(c);
}

void moved_and_restored(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *start = b;
    b += 2;
    b = start;
    b = b;
    free(b);
}

// The field still holds the first block, `b` the second.
void field_and_new_block(void)
{
    int32_t *b = malloc(sizeof(int32_t));
    if (!b)
        return;
    struct cell h;
    h.buf = b;
    b = malloc(sizeof(int32_t));
    if (!b)
    {
        free(h.buf);
        return;
    }
    free(b);
    free(h.buf);
}

void null_after_free(void)
{
    int32_t *b = malloc(sizeof(int32_t));
    if (!b)
        return;
    free(b);
    b = NULL;
}

void parameter_moved(_consumes _allocated int32_t *p)
{
    int32_t *start = p;
    p++;
    free(start);
}

void parameter_replaced(_consumes _allocated int32_t *p)
{
    free(p);
    p = malloc(sizeof(int32_t));
    if (!p)
        return;
    free(p);
}

static void set(int32_t *p)
    _ensures(*p == 3)
{
    *p = 3;
}

static void look(int32_t **p)
    _ensures(*p == _old(*p))
{
}

// Neither call changes `b`: one is given an address computed from it, the
// other says so.
void unchanged_by_calls(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b[0] = 1;
    set(&b[0]);
    look(&b);
    free(b);
}

/* A loop that fills a block, with another local or another block around. */
void refill_after_copy(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    int32_t *c = b;
    b = malloc(4 * sizeof(int32_t));
    if (!b) { free(c); return; }
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { b[i] = 1; }
    free(c);
    free(b);
}

void fill_then_move(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b) return;
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { b[i] = 1; }
    int32_t *c = b;
    b = NULL;
    free(c);
}
