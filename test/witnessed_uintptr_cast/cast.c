#include "pal.h"
#include <stddef.h>
#include <stdint.h>

void *recover(size_t n) _ghost_arg(void *live)
    _requires(_inline_pulse(exposed (prov_of $(live))))
    _requires(_inline_pulse(pure (in_footprint (prov_of $(live)) (SizeT.v $(n)))))
    _ensures(_inline_pulse(exposed (prov_of $(live))))
    _ensures(_inline_pulse(pure (addr_of $(return) == SizeT.v $(n))))
    _ensures(_inline_pulse(pure (prov_of $(return) == prov_of $(live))))
{
    return _with_cast_provenance(live, (void *)(uintptr_t)n);
}

/* The ordinary cast in the same TU must not pick up the witness. */
void *numeric(uintptr_t n) _ensures(_inline_pulse(pure (prov_of $(return) == None)))
{
    return (void *)n;
}
