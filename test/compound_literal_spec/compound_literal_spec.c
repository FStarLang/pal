#include "pal.h"
#include <stdint.h>

// A compound literal of a typedef'd struct inside an annotation: the
// annotation names the typedef, which must resolve to the struct tag.
typedef struct _HANDLE
{
    uint64_t Value;
} HANDLE;

#define HANDLE_NULL ((HANDLE){.Value = 0})
#define HANDLE_IS_NULL(h) ((h).Value == (HANDLE_NULL).Value)

HANDLE make(void)
    _ensures(!HANDLE_IS_NULL(return))
{
    HANDLE h = {.Value = 1};
    return h;
}

void use(void)
{
    HANDLE h = HANDLE_NULL;
    h = make();
    _assert(!HANDLE_IS_NULL(h));
}
