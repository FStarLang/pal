#include "pal.h"
#include <stdint.h>

/* Clang's implicit `struct __va_list_tag` is not visible by name, so a
   program may declare its own. A macro argument spelling
   `__builtin_va_list` does not make PAL declare clang's record here. */

#define UNUSED_TYPE(t)
UNUSED_TYPE(__builtin_va_list)

struct __va_list_tag {
  uint32_t x;
};

uint32_t tag_x(const struct __va_list_tag *t)
  _ensures(return == t->x)
{
  return t->x;
}
