#include "reach.h"

/* The callee is declared in a header; the caller is in another file. */
int32_t nf_other_file(void)
{
    int32_t x = 1;
    struct NF s;
    s.maybe = &x;
    s.n = 0;
    touch_nf(&s);
    return x;
}
