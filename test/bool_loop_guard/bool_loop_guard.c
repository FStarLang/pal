// A `_Bool` local in a loop guard is read anew on every iteration, and the
// read stays a statement of the guard block rather than a term under an `if`.
#include <stdbool.h>
#include <stddef.h>
#include "pal.h"

bool
all_below(size_t count)
{
    bool all = true;
    size_t index = 0;
    for (; all && index < count; ++index)
        _invariant(_live(all) && _live(index) && index <= count)
    {
        all = index + 1 < count;
    }
    return all;
}

int
count_while(bool go, int limit)
    _requires(limit >= 0)
{
    int n = 0;
    while (go || n < limit)
        _invariant(_live(n) && _live(go) && n >= 0 && n <= limit)
    {
        go = false;
        if (n >= limit)
            break;
        n = n + 1;
    }
    return n;
}
