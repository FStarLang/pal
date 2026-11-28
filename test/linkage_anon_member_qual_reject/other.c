#include "pal.h"
#include <stdint.h>
#define SECOND_TYPE const int32_t
#include "parts/../parts/record.h"

uint32_t tagged_first(struct tagged *t) { return t->first; }
