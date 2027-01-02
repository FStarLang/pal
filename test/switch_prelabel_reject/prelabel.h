#ifndef PRELABEL_H
#define PRELABEL_H

#include <stdint.h>

/* A declaration with an initializer, from a macro. */
#define COUNTER(name) int32_t name = 0

/* A function of the header, translated with each file that includes it. */
static inline int32_t in_header(int32_t v)
    _ensures(return == 1)
{
    int32_t r = 0;
    switch (v)
    {
        int32_t one = 1;
    case 1: r = one; break;
    default: r = one; break;
    }
    return r;
}

/* C: v == 1 sets 1, then 5; any other value leaves 0. */
static inline int32_t label_in_header(int32_t v)
    _ensures(return == 5)
{
    int32_t r = 0;
    switch (v)
    {
        { case 1: r = 1; }
        r = 5;
    default: break;
    }
    return r;
}

#endif
