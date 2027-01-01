#ifndef PTR_INT_OFFSET_H
#define PTR_INT_OFFSET_H

#include "pal.h"
#include <stddef.h>
#include <stdint.h>

struct pair { int32_t a; int32_t b; };
struct nest { int32_t x; struct pair in; int32_t arr[3]; int64_t w; };
struct holder { int32_t n; int32_t *p; };
typedef struct pair pair_t;
typedef uintptr_t addr_t;

/* The `T` that is `off` bytes into what `p` points at. */
#define AT(T, p, off) ((T *)((uintptr_t)(p) + (off)))

void set3(int32_t *q)
    _ensures(*q == 3);

#endif
