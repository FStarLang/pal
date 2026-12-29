#include "pal.h"
#include <stddef.h>

/* Contracts naming clang's implicit `__builtin_va_list`, the type behind
   `va_list`. Nothing else here uses it. The target is x86-64 Linux
   (`compile_flags.txt`). */

size_t va_size(void)
  _ensures(return == sizeof(__builtin_va_list))
{
  return 24;
}

size_t va_align(void)
  _ensures(return == _Alignof(__builtin_va_list))
{
  return 8;
}

size_t va_size_bad(void)
  _ensures(return == sizeof(__builtin_va_list))
{
  return sizeof(void *);
}
