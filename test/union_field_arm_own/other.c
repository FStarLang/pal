#include "union_field_arm_own.h"

/* Another translation unit asks for the ownership through the header. */
int twice(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p) && *q->u.a.p == 2) _ensures(return == 4)
{
    return fq(q) + fq(q);
}

/* Must fail. */
int twice_bad(const struct Q *q) _requires(q->u.a._active && _live(*q->u.a.p) && *q->u.a.p == 2) _ensures(return == 5)
{
    return fq(q) + fq(q);
}
