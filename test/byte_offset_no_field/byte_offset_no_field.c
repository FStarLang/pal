/* Test: `(T *)((uint8_t *)q + n)` where `*q` has no `T` field is plain,
 * provenance-preserving pointer arithmetic, as in stepping from one block of
 * an array of blocks to the next. */

#include "pal.h"
#include <stdint.h>
#include <stddef.h>

struct cell {
  int32_t n;
  int32_t m;
};

struct cell *step(_plain struct cell *c, size_t n)
  _ensures(_inline_pulse(pure ($(return) == $(c) +! $(n)))) {
  return (struct cell *)((uint8_t *)c + n);
}
