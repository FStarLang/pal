#include "pal.h"
#include <stdint.h>

/* A hint naming something that is not a field of the type is an error. */

struct params {
    void *cursor;
    uint32_t start;
};

struct outer {
    int32_t *req;
    struct params inner;
};

int32_t *read_req(_plain struct outer *o)
{
    _ghost_stmt($scattered(struct outer) $(o));
    _ghost_stmt($written(struct outer::cursor) $(o));
    return o->req;
}

/* So is a hint about storage nobody said is in pieces: a local the body has
   not written is storage, not pieces with values. */
int32_t *read_unscattered(void)
{
    struct outer s;
    _ghost_stmt($written(struct outer::req) $(&s));
    return s.req;
}
