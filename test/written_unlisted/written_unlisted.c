#include "pal.h"
#include <stdint.h>

/* Only `req` is named as written: a read of the unnamed `inner` is refused as
   before. */

struct params {
    void *cursor;
    uint32_t start;
};

struct outer {
    int32_t *req;
    struct params inner;
};

uint32_t read_start(_plain struct outer *o)
{
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($written(struct outer::req) $(o));
    return o->inner.start;
}
