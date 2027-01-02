#include "pal.h"
#include <stdint.h>

typedef int32_t (*cb_t)(int32_t *x);
typedef void (*out_t)(_out int32_t *s);

int32_t reads(int32_t *x)
    _ensures(return == *x);

void init_out(_out int32_t *s)
    _ensures(*s == 0);

extern cb_t tbl[2];
extern out_t out_tbl[2];
