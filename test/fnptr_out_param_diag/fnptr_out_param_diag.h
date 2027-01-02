#include "pal.h"
#include <stdint.h>

void init_out(_out int32_t *status);

struct hops {
    void (*init)(int32_t *status);
};
