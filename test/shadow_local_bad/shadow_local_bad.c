#include "pal.h"
#include <stdint.h>

/* Blocks are not scopes in the translation, so the inner `x` would stand for
   the outer one after its block ends and `return x` would return 2. */
int32_t shadow_local(void)
    _ensures(return == 1)
{
    int32_t x = 1;
    {
        int32_t x = 2;
        (void)x;
    }
    return x;
}

struct pair { uint16_t a; uint16_t b; };

/* Likewise for a parameter. */
uint16_t shadow_param(struct pair *q, struct pair *r)
    _requires(_live(*q) && _live(*r))
    _ensures(_live(*q) && _live(*r))
{
    {
        struct pair *q = r;
        q->b = 0;
    }
    return q->a;
}
