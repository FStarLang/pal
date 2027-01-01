// As in `fn_typedef_params`, with arguments the annotations exclude.

#include "pal.h"
#include <stdint.h>

typedef uint32_t small(_refine(this < 100) uint32_t n);
typedef small renamed;

small direct;
renamed chained;
__typeof__(small) type_of;

void direct_call(void) { direct(100); }
void chained_call(void) { chained(100); }
void type_of_call(void) { type_of(100); }
void block_scope_call(void) {
  extern small local;
  local(100);
}

typedef uint32_t first(_array const uint32_t *a, uint32_t n);
first get _requires(a._length == n && n > 0) _ensures(return == a[0]);

uint32_t get_first(_array const uint32_t *b) _requires(b._length == 4) {
  return get(b, 5);
}

typedef union { uint32_t r; uint32_t s; } word;
typedef _refine(this.r._active && this.r < 100) word small_word;
void take(small_word x) _ensures(x.r < 100);

void typedef_of_union(void) {
  word x;
  x.r = 500;
  take(x);
}
