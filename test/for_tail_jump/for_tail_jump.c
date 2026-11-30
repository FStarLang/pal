#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

/* A `for` loop whose body ends in a jump: the increment `i++` runs only
 * after an iteration that reaches the end of the body, or at a `continue`,
 * never after the final `break`, `return` or `goto`. */

/* The first index below n whose value is a multiple of m, scanning at most
 * 16 indices from start. The `break` is the last statement of the body. */
bool find_multiple(uint32_t start, uint32_t n, uint32_t m, uint32_t *at)
    _requires(m > 0)
    _ensures(return ==> *at < n)
{
    uint32_t i;
    uint32_t k;
    bool found = false;

    for (k = 0, i = start; k < 16 && i < n; k++, i++)
        _requires(!found)
        _ensures(found && i < n)
    {
        if (i % m != 0) {
            continue;
        }
        found = true;
        break;
    }
    *at = i;
    return found;
}

/* The same scan, leaving by `return` from the last statement of the body. */
uint32_t first_multiple(uint32_t start, uint32_t n, uint32_t m)
    _requires(m > 0 && start <= n)
    _ensures(return <= n)
{
    uint32_t i;

    for (i = start; i < n; i++)
        _invariant(_live(i))
        _invariant(i <= n)
    {
        if (i % m != 0) {
            continue;
        }
        return i;
    }
    return n;
}

/* The same scan, leaving by `goto` from the last statement of the body. */
uint32_t first_multiple_goto(uint32_t start, uint32_t n, uint32_t m)
    _requires(m > 0 && start <= n)
    _ensures(return <= n)
{
    uint32_t i;

    for (i = start; i < n; i++)
        _invariant(_live(i))
        _invariant(i <= n)
    {
        if (i % m != 0) {
            continue;
        }
        goto done;
    }
done:
    _ensures(i <= n)
    return i;
}

/* The tail `break` again, with a local first written in the body. The local
 * is per-iteration storage, given back at each jump and nowhere after the
 * last one. */
bool find_multiple_scratch(uint32_t start, uint32_t n, uint32_t m, uint32_t *at)
    _requires(m > 0)
    _ensures(return ==> *at < n)
{
    uint32_t i;
    uint32_t k;
    uint32_t r;
    bool found = false;

    for (k = 0, i = start; k < 16 && i < n; k++, i++)
        _requires(!found)
        _ensures(found && i < n)
    {
        r = i % m;
        if (r != 0) {
            continue;
        }
        found = true;
        break;
    }
    *at = i;
    return found;
}
