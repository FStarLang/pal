#ifndef SCRATCH_H
#define SCRATCH_H

#include <stdint.h>

/* A declaration a macro puts before the first label of a switch. */
#define SCRATCH(name) int32_t name

/* Traces compiled out: a block, and a loop, that do nothing. */
#define TRACE(x) { (void)(x); }
#define DBG(x) do { } while (0)

typedef enum { TILE_DOT = 1, TILE_LINE = 2, TILE_BOX = 4 } tile_t;

int32_t tile_sides(tile_t t)
    _ensures(return == 4);

#endif
