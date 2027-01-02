#include <stdint.h>

/* A size written through a macro, in a function defined in a header. */
#define SKIP_SIZE(m) ((void)sizeof(int32_t[(m)++]))

static inline int32_t header_skip(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    SKIP_SIZE(m);
    return m;
}
