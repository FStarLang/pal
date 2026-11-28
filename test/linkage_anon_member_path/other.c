#include "pal.h"
#include <stdint.h>
#include "parts/../parts/record.h"

uint32_t tagged_tag_again(struct tagged *t) _ensures(return == t->tag) {
    return t->tag;
}
