#include "pal.h"
#include <stdint.h>
#define HDR_LIMIT 50
#include "c_locations.h"

/* A second translation unit: it has its own copy of the header's
   `static inline` functions, placed in the header like the first. */
int32_t other_user(int32_t x)
    _requires(x > -20 && x < 20)
{
    int32_t a = hdr_double(x);
    return hdr_inc_bad(a);
}
