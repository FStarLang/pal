#include "shared.h"

int32_t shared;

void reset_shared(void)
    _requires(_live(shared))
    _ensures(_live(shared) && shared == 0)
{
    shared = 0;
}
