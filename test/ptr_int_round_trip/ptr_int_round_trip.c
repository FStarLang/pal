// Test: `(T *)(uintptr_t)p` is `p` in code and in contracts (#641), and
// `CONTAINING_RECORD` with the Windows SDK's `&((T *)0)->f` offset is the
// container projection (#642). The `_bad` functions are false in C and must
// fail (expected-verification-failures.txt).

#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define CONTAINING_RECORD(address, type, field) \
    ((type *)((char *)(address) - (uintptr_t)(&((type *)0)->field)))

struct inner { int32_t marker; };
struct outer { int32_t value; struct inner node; };

int read_back(int *p)
    _requires(*p == 1)
    _ensures(return == 1)
{
    return *(int *)(uintptr_t)p;
}

_plain int *ret_round_trip(int *p)
    _ensures(return == (int *)(uintptr_t)p)
{
    return (int *)(uintptr_t)p;
}

/* q is (int *)(uintptr_t)p, in code and in the contract alike. */
void contract_round_trip_bad(int *p)
{
    int *q = (int *)(uintptr_t)p;
    _assert(p != NULL && q != (int *)(uintptr_t)p);
}

void containing_record(struct outer *o)
{
    struct outer *p = CONTAINING_RECORD(&o->node, struct outer, node);
    _assert(p == o);
}

/* A cast to another type converts the recovered pointer. */
void void_outer(struct outer *o)
{
    struct outer *p = (void *)((char *)&o->node - offsetof(struct outer, node));
    _assert(p == o);
}

void u8_outer(struct outer *o)
{
    uint8_t *q = (uint8_t *)((char *)&o->node - offsetof(struct outer, node));
    _assert(q == (uint8_t *)o);
}

/* `+ 1` moves one byte, not one struct outer. */
void outer_cast_bad(struct outer *o)
{
    uint8_t *q = (uint8_t *)((char *)&o->node -
                             (uintptr_t)&((struct outer *)0)->node) + 1;
    _assert(q == (uint8_t *)(o + 1));
}

/* A one-byte pointee subtracts bytes. */
void bool_lhs(struct outer *o)
{
    struct outer *p =
        (struct outer *)((bool *)&o->node - offsetof(struct outer, node));
    _assert(p == o);
}

/* The subtraction is scaled by sizeof(int32_t): p is 12 bytes below o. */
void scaled_bad(struct outer *o)
{
    struct outer *p = (struct outer *)((int32_t *)&o->node -
                                       (uintptr_t)&((struct outer *)0)->node);
    _assert(p == o);
}

/* The same scaled subtraction with `offsetof`, which verified before #642. */
void scaled_offsetof_bad(struct outer *o)
{
    struct outer *p = (struct outer *)((int32_t *)&o->node -
                                       offsetof(struct outer, node));
    _assert(p == o);
}

/* The subtrahend is an address, not an offset. */
void non_null_base_bad(struct outer *o)
{
    struct outer *p =
        (struct outer *)((char *)&o->node - (uintptr_t)&o->node);
    _assert(p == o);
}
