// A qualified `size_t` member: the translation keeps only `size_t` spelled as
// such abstract and gives `const size_t` the host's width. Under `--portable`
// the struct's layout for 32-bit pointers must not be worked out with an
// 8-byte member: that would prove `offsetof(struct const_sz, p) == 8` for
// ILP32 targets, where it is 4. The translation keeps the host's layout
// instead, which the abstract target does not support, so the struct's own
// lemmas fail.
#include <stddef.h>
#include "pal.h"

struct const_sz {
  const size_t n;
  void *p;
};

_requires(s != NULL) _ensures(return == s->n)
size_t const_sz_n(const struct const_sz *s) { return s->n; }
