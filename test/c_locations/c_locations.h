#ifndef C_LOCATIONS_H
#define C_LOCATIONS_H
#include <stdint.h>

/* Annotations and statements from a header macro are placed where the
   macro is used. */
#define HDR_ASSERT_SMALL(v) _assert((v) < 10)
#define HDR_TWICE(v) \
    {                \
        (v) += 1;    \
        (v) += 1;    \
    }

/* Code in a header is placed in the header. A `static inline` function is
   translated once per translation unit that includes it, here with a
   different contract in each. */
#ifndef HDR_LIMIT
#define HDR_LIMIT 100
#endif

static inline int32_t hdr_inc_bad(int32_t x)
    _requires(x < HDR_LIMIT)
{
    int32_t y = x + 1;
    _assert(y > 0);
    return y;
}

static inline int32_t hdr_double(int32_t x)
    _requires(x > -100 && x < 100)
    _ensures(return == x + x)
{
    int32_t y = x;
    y = y + x;
    return y;
}

#endif
