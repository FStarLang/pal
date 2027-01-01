#ifndef SHAPES_H
#define SHAPES_H

#include <stdint.h>

typedef enum {
    SHAPE_EMPTY = 0,
    SHAPE_DOT = 1,
    SHAPE_LINE = 2,
    SHAPE_BOX = 4
} shape_t;

#define SHAPE_NONE 0

int32_t corners(shape_t s, int32_t a)
    _requires(0 <= a && a <= 100)
    _ensures(return >= 0);

#endif
