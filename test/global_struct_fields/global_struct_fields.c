#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

struct prefs {
    bool enabled;
    int32_t verbose;
};

struct prefs prefs;

bool read_enabled(void)
    _requires(_inline_pulse(bool_t_pts_to $(&prefs.enabled) 0.5R $`v))
    _ensures(_inline_pulse(bool_t_pts_to $(&prefs.enabled) 0.5R $`v **
                          pure ($(return) == $`v)))
{
    return prefs.enabled;
}

int32_t read_verbose(void)
    _requires(_inline_pulse(int32_t_pts_to $(&prefs.verbose) 0.5R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&prefs.verbose) 0.5R $`v **
                          pure ($(return) == $`v)))
{
    return prefs.verbose;
}

void set_verbose(int32_t value)
    _requires(_inline_pulse(int32_t_pts_to $(&prefs.verbose) 1.0R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&prefs.verbose) 1.0R $(value)))
{
    prefs.verbose = value;
}

void reset_prefs(void)
{
    prefs.enabled = false;
    prefs.verbose = 0;
}

int32_t counter;

void reset_counter(void)
{
    counter = 0;
}

void call_with_owned_global(void)
    _requires(_inline_pulse(int32_t_pts_to $(&counter) 1.0R $`v))
    _ensures(_inline_pulse(exists* (v: Int32.t). int32_t_pts_to $(&counter) 1.0R v))
{
    reset_counter();
}
