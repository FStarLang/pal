#include "pal.h"
#include <stdint.h>

/* Where there is nowhere to evaluate the operand ahead of the assignment. */

void in_loop_condition(void)
{
  int32_t a[4] = {1, 1, 1, 1};
  int32_t i = 0;
  while ((a[i++] += 2) == 7)
    _invariant(_live(i))
  {
  }
}

void maybe_evaluated(int c)
{
  int32_t a[4] = {1, 1, 1, 1};
  int32_t i = 0;
  if (c && a[i++]++ == 7) {
  }
}

int32_t in_arm(int c)
{
  int32_t a[4] = {1, 1, 1, 1};
  int32_t i = 0;
  return c ? a[i++] -= 1 : 0;
}
