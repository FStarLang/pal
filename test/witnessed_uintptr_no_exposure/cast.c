#include "pal.h"
#include <stddef.h>
#include <stdint.h>

void missing_exposure(size_t n) _ghost_arg(void *live)
    _requires(_inline_pulse(pure (in_footprint (prov_of $(live)) (SizeT.v $(n)))))
{
    (void)_with_cast_provenance(live, (void *)(uintptr_t)n);
}
