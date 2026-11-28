#include "pal.h"
#include <stdint.h>
#include "parts/record.h"

uint32_t tagged_tag(struct tagged *t) { return t->tag; }
