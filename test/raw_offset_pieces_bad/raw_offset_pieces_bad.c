#include "pal.h"
#include <stdint.h>

struct queue
{
    uint16_t count;
    uint16_t limit;
    uint8_t class_count;
    uint8_t single_execution : 1;
    uint8_t reserved : 7;
};

/* Owning `count` and `limit` at raw offsets says nothing about
   `class_count`, so reading it has no ownership to read with. */
uint8_t classes(_plain struct queue const *queue)
    _requires(_inline_pulse(
        uint16_t_pts_to $(queue) 1.0R $`c **
        uint16_t_pts_to ($(queue) +! 2sz) 1.0R $`l))
    _ensures(_inline_pulse(
        uint16_t_pts_to $(queue) 1.0R $`c **
        uint16_t_pts_to ($(queue) +! 2sz) 1.0R $`l))
{
    return queue->class_count;
}
