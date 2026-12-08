#include "pal.h"
#include <stdint.h>

// A cycle of calls with no `_decreases`: nothing says these terminate, so
// they are divergent, and each calls the other's declaration.
int is_odd(uint32_t n)
    _ensures(return == (n % 2 == 1));

int is_even(uint32_t n)
    _ensures(return == (n % 2 == 0))
{
    if (n == 0) return 1;
    return is_odd(n - 1);
}

int is_odd(uint32_t n)
    _ensures(return == (n % 2 == 1))
{
    if (n == 0) return 0;
    return is_even(n - 1);
}

// Direct recursion without a measure is the one-function case of the same.
void clear(uint32_t *p, uint32_t n)
    _requires(*p == n)
    _ensures(*p == 0)
{
    if (*p == 0) return;
    *p = *p - 1;
    clear(p, n - 1);
}

// A terminating caller of a divergent function is divergent in turn.
int parity(uint32_t n)
    _ensures(return == (n % 2))
{
    if (is_even(n)) return 0;
    return 1;
}
