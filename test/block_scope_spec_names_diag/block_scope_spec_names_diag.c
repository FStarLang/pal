#include "pal.h"
#include <stdint.h>

enum E { K = 1 };

/* The inner `K` is 2; its value is not available to a specification. */
void enumerator(void) {
  struct L { enum { K = 2 } e; };
  _assert(K == 1);
}
