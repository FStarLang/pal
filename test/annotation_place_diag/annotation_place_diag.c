// Annotations PAL does not read are refused, not dropped (#728).

#include "pal.h"
#include <stdint.h>

union _refine(this.r < 100) tagged { uint32_t r; uint32_t s; };
typedef union _refine(this.r < 100) { uint32_t r; uint32_t s; } anonymous;
enum _refine(this < 2) choice { A, B, C = 7 };

typedef uint32_t spec(uint32_t n) _requires(n < 100);
typedef spec spec_again;
spec direct;
spec_again chained;
