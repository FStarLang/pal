#include "pal.h"
#include <stdint.h>

struct cell {
    uint32_t value;
};

struct fixed {
    struct cell cells[2];
};

uint32_t first_fixed(struct fixed *p)
    _ensures(return == p->cells[0].value)
{
    return p->cells->value;
}

union version {
    uint64_t cas;
    char end;
};

struct item {
    uint32_t tag;
    union version data[];
};

uint64_t *first_cas(_plain struct item *p)
    _ensures(_inline_pulse(pure ($(return) ==
        ($(p) +! Struct_item.struct_item_offsetof_data))))
{
    return &p->data->cas;
}
