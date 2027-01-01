#include "pal.h"
#include <stddef.h>
#include <stdint.h>

// Each initial value breaks the refinement that every contract holding the
// global states.
typedef _refine(this < 5) uint32_t small;
struct _refine(this.n < 5) box { uint32_t n; };
union either { struct box d; uint32_t z; };
struct outer { uint32_t a; struct box b; };
struct field { small n; };
struct _refine(this.m < 3) bits { uint32_t m : 3; uint32_t k : 4; };
struct _refine_value(uint32_t w, this.n == w && w < 5) valued { uint32_t n; };
struct named { const char *name; _refine(this == NULL) char *q; };

small scalar = 7;
_refine(this > 0) uint32_t zeroed;
static small internal = 9;
struct box whole = {7};
struct field field = {9};
struct outer nested = {1, {9}};
union either member = {.d = {9}};
small elems[3] = {1, 2, 9};
struct box boxes[2] = {{1}, {9}};
struct field fields[2] = {{1}, {9}};
struct fieldses { struct field f[2]; } fieldses = {{{1}, {9}}};
small table[40] = {0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4,
                   0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 5, 2, 3, 4, 0, 1, 2, 3, 4};
struct bits bits = {5, 2};
struct valued valued = {12};
struct named named = {"a", "b"};
uint32_t redeclared = 9;
extern small redeclared;

small rd(void) _requires(_live(scalar)) _ensures(_live(scalar))
{ return scalar; }
