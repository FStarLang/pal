#include "pal.h"
#include <stdint.h>
#include "parts/record.h"

uint32_t tagged_tag(struct tagged *t) _ensures(return == t->tag) {
    return t->tag;
}
