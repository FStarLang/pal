#include "pal.h"
#include <stdint.h>

struct pair
{
    uint32_t left;
    uint32_t right;
};

/* Only `left` is owned, so a write to `right` through a copy of the
   parameter is a write to storage the function does not hold. */
void other_field_through_copy(_plain struct pair *pair)
    _requires(_inline_pulse(uint32_t_pts_to $(&pair->left) 1.0R $`left))
    _ensures(_inline_pulse(uint32_t_pts_to $(&pair->left) 1.0R $`left))
{
    struct pair *target = pair;
    target->right = 1;
}
