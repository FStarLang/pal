#include "pal.h"
#include <stdint.h>

void set0(_array uint32_t *a)
    _requires(a._length >= 1)
    _ensures(a._length == _old(a._length) && a[0] == 7);

/* `&b[4]` lends the rest of a byte array, which is not an array of `uint32_t`. */
void bytes_bad(void)
{
    uint8_t b[16] = {0};
    set0((uint32_t *)&b[4]);
}
