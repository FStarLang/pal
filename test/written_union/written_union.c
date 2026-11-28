#include "pal.h"
#include <stdint.h>

/* `$written` cannot stand in for a union's active member. */

union num {
    uint32_t m;
    int32_t n;
};

/* A member of a union is not a field of an object in pieces. (A union-typed
   field of a struct is: see written_union_field and its rejects.) */
uint32_t read_member(_plain union num *p)
{
    _ghost_stmt($written(union num::m) $(p));
    return p->m;
}
