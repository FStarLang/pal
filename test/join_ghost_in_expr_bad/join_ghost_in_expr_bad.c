#include "pal.h"
#include <stdint.h>

/* A ghost step inside an expression may write what only the model holds,
 * as a `_ghost_stmt` statement may, so the `if` join after it keeps main's
 * frame: `*p` is bound afresh, and the false `*p == 1` is rejected (#610,
 * #630). */
int32_t expr_ghost_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    int32_t r = (_ghost_stmt(int32_t_write $(p) 1l), 0);
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}
