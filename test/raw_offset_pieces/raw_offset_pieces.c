#include "pal.h"
#include <stdbool.h>
#include <stdint.h>

struct queue
{
    uint16_t count;
    uint16_t limit;
    uint8_t class_count;
    uint8_t single_execution : 1;
    uint8_t reserved : 7;
};

/* A contract can own a struct in pieces at raw byte offsets from the
   pointer -- the only way it can name the storage unit a bit-field lives in,
   since a bit-field has no address in C. Each piece is a scalar points-to of
   exactly the type of the field (or bit-field unit) at that offset, and the
   struct's own points-to is never named, so the fields are accessed at the
   addresses the contract holds them at. */
bool may_start(_plain struct queue const *queue)
    _requires(_inline_pulse(
        uint16_t_pts_to $(queue) 1.0R 0us **
        uint16_t_pts_to ($(queue) +! 2sz) 1.0R 1us **
        uint8_t_pts_to ($(queue) +! 5sz) 1.0R 0uy))
    _ensures(_inline_pulse(
        uint16_t_pts_to $(queue) 1.0R 0us **
        uint16_t_pts_to ($(queue) +! 2sz) 1.0R 1us **
        uint8_t_pts_to ($(queue) +! 5sz) 1.0R 0uy))
    _ensures(return)
{
    return queue->count < queue->limit &&
        queue->single_execution == 0;
}

/* A write to an ordinary field held at a raw offset. */
void bump(_plain struct queue *queue)
    _requires(_inline_pulse(
        uint16_t_pts_to $(queue) 1.0R $`c **
        uint16_t_pts_to ($(queue) +! 2sz) 1.0R $`l **
        pure (UInt16.v $`c < UInt16.v $`l)))
    _ensures(_inline_pulse(
        uint16_t_pts_to $(queue) 1.0R (UInt16.add_mod $`c 1us) **
        uint16_t_pts_to ($(queue) +! 2sz) 1.0R $`l))
{
    if (queue->count < queue->limit)
        queue->count = queue->count + 1;
}
