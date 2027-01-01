#include "pal.h"
#include <stddef.h>
#include <stdint.h>

// A contract that holds a mutable global states its type's refinements, so
// the initial value has to satisfy them.
typedef _refine(this < 5) uint32_t small;
struct _refine(this.n < 5) box { uint32_t n; };
struct _refine(this.lo <= this.hi) range { uint32_t lo; uint32_t hi; };
struct boxes { struct box a[2]; };
union either { struct box d; uint32_t z; };
small z;
small g = 3;
small folded = 1 + 2;
_refine(this < 5) uint32_t v = 4;
struct box b = {4};
struct range r = {1, 2};
struct range rz;
small arr[3] = {1, 2, 3};
struct box sb[2] = {{1}, {4}};
struct boxes bs = {{{1}, {4}}};
struct boxes bsz;
union either e = {.d = {3}};
union either e2 = {.z = 30};
// A string is not a constant here, and nothing is known of its address.
struct named { const char *name; small n; } nm = {"abc", 3};
// States no refinement, so none is checked.
_plain small p = 100;
extern small ex;
struct bits { uint32_t m : 3; uint32_t k : 4; small n; } bt = {1, 2, 3};
_refine(this != NULL) uint32_t *gp = &v;
struct _refine_value(uint32_t w, this.n == w && w < 5) valued { uint32_t n; } val = {2};
_pure uint32_t lim(uint32_t x) { return x + 1; }
struct _refine(this.n < lim(7)) viafn { uint32_t n; } vf = {6};
small g2[2][2] = {{1,2},{3,4}};
_refine(this < 0) int32_t neg = -3;

// Every element is looked at, however long the table is.
small table[40] = {0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4,
                   0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4};
small zeroes[100000];

uint32_t rd(void) _requires(_live(g)) _ensures(_live(g)) _ensures(return < 5) { return g; }
