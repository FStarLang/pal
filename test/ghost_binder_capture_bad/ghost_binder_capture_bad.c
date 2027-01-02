#include "pal.h"
#include <stdint.h>

// `return` of a `_pure` function is `ret` in its F* definition, so the binder
// `ret` would make the claim say that 100 is at least 100. PAL warns that the
// function is not an F* definition, and as a `fn` the claim is about what it
// returns, which is false for `a` below 100.
_pure int32_t ident(int32_t a)
  _ensures((_Bool)_inline_pulse((fun (ret: Int32.t) -> Int32.v $(return) >= 100) 100l))
{
  return a;
}

// The same, with the binder right after `).`.
_pure int32_t ident_dot(int32_t a)
  _ensures((_Bool)_inline_pulse((forall (k:nat).let ret = 100l in Int32.v $(return) >= 100)))
{
  return a;
}
