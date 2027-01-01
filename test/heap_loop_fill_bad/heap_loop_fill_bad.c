#include <stdlib.h>
#include "pal.h"

unsigned char first(_array const unsigned char *p, size_t n)
    _requires(p._length == n && n >= 1)
{
    return p[0];
}

/* The loop may leave early, so not every cell holds a value. */
void pass_unwritten(size_t n, int c)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)malloc(n);
    if (b == NULL) return;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n)
        _invariant(_forall(size_t j, j < k ==> b[j] == 0))
    {
        if (c == 1) break;
        b[k] = 0;
    }
    first(b, n);
    free(b);
}

/* The zeros `calloc` left are gone. */
void stale_zero(size_t n)
    _requires(1 <= n && n <= 100)
{
    unsigned char *b = (unsigned char *)calloc(n, sizeof(unsigned char));
    if (b == NULL) return;
    for (size_t k = 0; k < n; k++)
        _invariant(k <= n && b._length == n)
        _invariant(_forall(size_t j, j < n ==> b[j] <= 5))
    {
        b[k] = 5;
    }
    unsigned char z = b[0];
    _assert(z == 0);
    free(b);
}
