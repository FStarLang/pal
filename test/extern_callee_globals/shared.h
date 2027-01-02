#include <stdbool.h>
#include <stdint.h>
#include "pal.h"

/* Defined in `counter.c`. */
extern int32_t shared;

/* Defined in another translation unit, with no contract. */
void notify(void);

void reset_shared(void)
    _requires(_live(shared))
    _ensures(_live(shared) && shared == 0);
