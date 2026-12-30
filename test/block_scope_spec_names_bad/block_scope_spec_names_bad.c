#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* Each claim is true of the file-scope declaration only, which the one in the
   function hides. */

struct S { int32_t a; };
union U { uint8_t b; };
typedef uint64_t T;

void bad_struct(void) {
  struct S { int32_t a; int32_t b; int32_t c; };
  _assert(sizeof(struct S) == 4);
}

void bad_union(void) {
  union U { uint8_t b[20]; };
  _assert(sizeof(union U) == 1);
}

void bad_typedef(void) {
  typedef uint8_t T;
  _assert(sizeof(T) == 8);
}

void bad_cast(uint64_t x) _requires(x == 4294967296) {
  typedef uint32_t T;
  _assert((T)x == x);
}

void bad_binder(void) {
  typedef uint8_t T;
  _assert(_exists(T i, i == 256));
}

void bad_invariant(uint32_t n) {
  typedef uint8_t T;
  uint32_t i = 0;
  while (i < n) _invariant(_live(i)) _invariant(sizeof(T) == 8) { i = i + 1; }
}

void bad_if(uint32_t n) {
  typedef uint8_t T;
  if (n > 3) _ensures(sizeof(T) == 8) { n = 1; } else { n = 2; }
}

uint32_t bad_label(uint32_t n) {
  typedef uint8_t T;
  if (n > 3) goto out;
  n = 1;
out: _ensures(sizeof(T) == 8)
  return 0;
}

void bad_ghost(void) {
  typedef uint8_t T;
  _ghost_stmt(let n : (y:SizeT.t{y == 8sz}) = $(sizeof(T)));
}

void bad_variable(void) {
  uint8_t T = 1;
  _assert(sizeof(T) == 8);
}
