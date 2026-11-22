#include "pal.h"
#include <stdint.h>

void *missing_footprint(uintptr_t n) _ghost_arg(void *live)
    _requires(_inline_pulse(exposed (prov_of $(live))))
    _ensures(_inline_pulse(exposed (prov_of $(live))))
{
    return _with_cast_provenance(live, (void *)n);
}
