#include <stdlib.h>
#include "pal.h"

/* A loop or an arm that stores into a fresh block leaves the block with other
   contents than it had before; the code after it still frees it, passes it on
   or returns it. */

struct pt { int x; int y; };

unsigned char first(_array const unsigned char *p, size_t n)
    _requires(p._length == n && n >= 1)
    _ensures(p._length == n && return == p[0])
{
    return p[0];
}

void set_first(_array unsigned char *p, size_t n)
    _requires(p._length == n && n >= 1)
    _ensures(p._length == n)
{
    p[0] = 1;
}

void loop_fill(size_t n)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)malloc(n);
    if (b == NULL) return;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
    {
        b[k] = 0;
    }
    free(b);
}

/* Two blocks, a struct element type, nested loops, `break` and `continue`. */
void two_blocks(size_t n, int c)
    _requires(1 <= n && n <= 100)
{
    struct pt *a = (struct pt *)malloc(n * sizeof(struct pt));
    if (a == NULL) return;
    _array int *b = (int *)malloc(n * sizeof(int));
    if (b == NULL) {
        free(a);
        return;
    }
    for (size_t i = 0; i < 3; i++)
        _invariant(i <= 3)
    {
        size_t k = 0;
        while (k < n)
            _invariant(k <= n)
        {
            struct pt v = {1, 2};
            if (c == 3) break;
            a[k] = v;
            k = k + 1;
            if (c == 4) continue;
            b[k - 1] = 7;
        }
    }
    free(b);
    free(a);
}

/* The invariant says which cells the loop has written, so a callee that needs
   every cell written can have the block. */
void fill_and_pass(size_t n)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)malloc(n);
    if (b == NULL) return;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n && b._length == n)
        _invariant(_forall(size_t j, j < k ==> b[j] == 5))
    {
        b[k] = 5;
    }
    unsigned char z = b[0];
    _assert(z == 5);
    first(b, n);
    set_first(b, n);
    free(b);
}

_allocated _nullable _array unsigned char *fill_and_return(size_t n)
    _requires(1 <= n && n <= 100)
    _ensures(return != 0 ==> return._length == n
             && _forall(size_t j, j < n ==> return[j] == 0))
{
    unsigned char *b = (unsigned char *)malloc(n);
    if (b == NULL) return NULL;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
        _invariant(_forall(size_t j, j < k ==> b[j] == 0))
    {
        b[k] = 0;
    }
    return b;
}

int fill_goto(size_t n)
    _requires(1 <= n && n <= 100)
{
    int r = 0;
    unsigned char *b = (unsigned char *)malloc(n);
    if (b == NULL) return 1;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
    {
        if (k == 5) {
            r = 2;
            goto out;
        }
        b[k] = 0;
    }
out:
    free(b);
    return r;
}

/* A loop that only reads keeps what is known about the contents. */
void read_only(size_t n)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    unsigned char s = 0;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
    {
        s = b[k];
    }
    unsigned char z = b[0];
    _assert(z == 0);
    free(b);
}

/* The call needs the cells as values, the store does not; every way round the
   loop comes back to one view of the block. */
void pass_in_loop(size_t n)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
    {
        if (k == 4) {
            set_first(b, n);
            continue;
        }
        b[k] = 3;
    }
    set_first(b, n);
    free(b);
}

/* One block, not an array of them. */
void single(size_t n)
{
    struct pt *b = (struct pt *)malloc(sizeof(struct pt));
    if (b == NULL) return;
    b->x = 0;
    b->y = 0;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
    {
        b->x = 3;
    }
    free(b);
}

/* The arms leave the block changed, and in different views. */
void arms(size_t n, int c)
    _requires(3 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    int r = 0;
    if (c == 1) {
        for (size_t k = 0; k < n; k++)
            _invariant(k <= n)
        {
            b[k] = 4;
        }
    }
    if (c == 2) _ensures(r <= 1) {
        set_first(b, n);
        r = 1;
    } else {
        b[1] = 2;
    }
    b[2] = 5;
    free(b);
}

void cases(size_t n, int c)
    _requires(3 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    int r = 0;
    switch (c) {
    case 1: set_first(b, n); r = 1; break;
    case 2: b[1] = 2; break;
    default: r = 3;
    }
    free(b);
}

void written_arm_then_pass(size_t n, int c)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    if (c == 1) {
        b[0] = 4;
    }
    set_first(b, n);
    free(b);
}
