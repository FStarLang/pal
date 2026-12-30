/* Found through the relative `-I include` of the test Makefile: named
   include/location_comments.h, as through an absolute one. */
static inline int32_t header_bad(int32_t x)
    _requires(x > -10 && x < 10)
{
    int32_t y = x;
    _assert(y > 0);
    return y;
}
