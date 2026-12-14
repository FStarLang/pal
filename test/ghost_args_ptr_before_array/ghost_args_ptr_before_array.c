#include <stddef.h>
#include <stdint.h>
#include "pal.h"

struct arena { size_t used; };

void copy_text(struct arena *a, const _array char *src, size_t len)
  _requires(src._length == len)
{
  if (len > 0) { char c = src[0]; (void)c; }
}

void caller(struct arena *a) {
  char buf[4] = {'a', 'b', 'c', 0};
  copy_text(a, buf, 4);
}
