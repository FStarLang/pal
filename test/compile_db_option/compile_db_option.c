#include "pal.h"
#include <stdint.h>

/* `pal_opts` selects build/compile_flags.txt with `-p`, which defines K as 1.
 * The compile_flags.txt beside this file defines K as 2; were it read, the
 * postcondition would fail. */
#ifndef K
#define K 1
#endif

int32_t f(void)
  _ensures(return == 1)
{
  return K;
}
