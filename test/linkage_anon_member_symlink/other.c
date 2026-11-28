#include "pal.h"
#include <stdint.h>
#include "inc/record.h"

uint32_t tagged_tag_again(struct tagged *t) _ensures(return == t->tag) {
    return t->tag;
}
