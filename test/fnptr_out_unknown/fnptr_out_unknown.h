#include "pal.h"
#include <stdint.h>

void init_out(_out int32_t *status)
    _ensures(*status == 0);

struct ops {
    _refine((_slprop) _inline_pulse(
        is_valid $(this) true
            (pre_of Funcptr_init_out.func_init_out__fp)
            (post_of Funcptr_init_out.func_init_out__fp)))
    void (*init)(_out int32_t *status);
};
