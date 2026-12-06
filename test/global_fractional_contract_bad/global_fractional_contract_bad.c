#include "pal.h"
#include <stdint.h>

int32_t counter;

/* Half a permission does not allow a write. */
void write_counter(void)
    _requires(_inline_pulse(int32_t_pts_to $(&counter) 0.5R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&counter) 0.5R 1l))
{
    counter = 1;
}
