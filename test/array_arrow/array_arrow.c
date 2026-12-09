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

uint32_t first_star_dot(struct fixed *p)
    _ensures(return == p->cells[0].value)
{
    return (*p->cells).value;
}

void write_star(struct fixed *p, struct cell c)
    _ensures(p->cells[0].value == c.value)
{
    *p->cells = c;
}

struct grid {
    struct cell m[2][3];
};

void nested(struct grid *g)
    _ensures(g->m[0][0].value == 1 && g->m[1][0].value == 2)
{
    (**g->m).value = 1;
    g->m[1]->value = 2;
}
