#include "pal.h"
#include <stdint.h>
#include "callees.h"

int32_t id(int32_t x)
{
    return x;
}

void set9(int32_t *q)
{
    *q = 9;
}

int32_t set9_ret(int32_t *q)
{
    *q = 9;
    return 1;
}

int32_t neg(int32_t a)
{
    return -a;
}

void put9(int32_t *q)
{
    *q = 9;
}

int32_t plain0(_plain int32_t *q)
{
    return 0;
}
