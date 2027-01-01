#include "lend.h"

/* A second translation unit using the header's macro, in a `static`
 * function. */
static bool positive_checked(int32_t *p)
{
  return *p > 0 && CHECK_LENT(p);
}

int32_t count_checked(int32_t *p, int32_t *q)
{
  return (int32_t)positive_checked(p) + (int32_t)positive_checked(q);
}
