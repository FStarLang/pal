#include "pal.h"
#include <stdint.h>

struct prefs {
    int32_t verbose;
};

struct prefs prefs;

void write_verbose(void)
    _requires(_inline_pulse(int32_t_pts_to $(&prefs.verbose) 0.5R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&prefs.verbose) 0.5R 1l))
{
    prefs.verbose = 1;
}
