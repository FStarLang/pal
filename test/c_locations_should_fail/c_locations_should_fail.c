#include "pal.h"
#include <stdint.h>

/* `make verify` shows the C location of F*'s error (issue #679): the
   should-fail lines name the call whose precondition fails. */
void take_positive(int32_t x)
    _requires(x > 0);

void pass_zero(int32_t x)
    _requires(x >= 0 && x < 10)
{
    int32_t y = x * 2;
    take_positive(y);
}
