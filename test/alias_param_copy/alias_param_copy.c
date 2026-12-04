#include "pal.h"
#include <stdint.h>

struct pair
{
    uint32_t left;
    uint32_t right;
};

/* A local initialised from a pointer parameter, and never rebound, is a
   second name for the parameter's pointee: an access through it needs
   exactly the ownership an access through the parameter would. Here the
   contract owns only the `left` field, so the write through `target` is a
   write to that field's own storage, with no whole struct to open. */
void field_through_copy(_plain struct pair *pair)
    _requires(_inline_pulse(uint32_t_pts_to $(&pair->left) 1.0R $`left))
    _ensures(_inline_pulse(uint32_t_pts_to $(&pair->left) 1.0R 1ul))
{
    struct pair *target = pair;
    target->left = 1;
}

/* The same copy of a pointer the contract owns whole. */
void whole_through_copy(struct pair *pair)
    _requires(pair->right < 100)
    _ensures(pair->left == pair->right + 1)
{
    struct pair *target = pair;
    target->left = target->right + 1;
}
