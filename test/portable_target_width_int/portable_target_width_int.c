// A struct with a member whose width the target picks but the translation
// fixes at the host's (`ptrdiff_t` is `long`). Under `--portable` its layout
// for 32-bit pointers must not be worked out with an 8-byte `ptrdiff_t`: that
// would prove `offsetof(struct diff_ptr, p) == 8` for ILP32 targets, where it
// is 4. The translation keeps the host's layout instead, which the abstract
// target does not support, so the struct's own lemmas fail.
#include <stddef.h>
#include <stdint.h>
#include "pal.h"

struct diff_ptr {
  ptrdiff_t d;
  void *p;
};

_requires(s != NULL) _ensures(return == s->d)
ptrdiff_t diff_of(const struct diff_ptr *s) { return s->d; }
