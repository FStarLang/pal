#include "pal.h"
#include <stdint.h>

struct prefs {
    int32_t verbose;
    int32_t other;
};

struct prefs prefs;
int32_t counter;

int32_t read_with_whole_struct(void)
    _requires(_inline_pulse(Struct_prefs.struct_prefs_pts_to $(&prefs) 0.5R $`v))
    _ensures(_inline_pulse(Struct_prefs.struct_prefs_pts_to $(&prefs) 0.5R $`v))
{
    return prefs.verbose;
}

int32_t read_with_other_global(void)
    _requires(_inline_pulse(int32_t_pts_to $(&counter) 0.5R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&counter) 0.5R $`v))
{
    return prefs.verbose;
}

int32_t read_with_other_field(void)
    _requires(_inline_pulse(int32_t_pts_to $(&prefs.other) 0.5R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&prefs.other) 0.5R $`v))
{
    return prefs.verbose;
}
