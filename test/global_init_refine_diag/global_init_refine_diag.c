#include "pal.h"
#include <stdint.h>

// The record's type already assumes its fields' refinements, so a value that
// PAL cannot write down is refused rather than quantified over.
typedef _refine(this < 5) uint32_t small;
struct tail { small n; uint32_t d[]; };

struct tail given = {9};
struct tail zeroed;
