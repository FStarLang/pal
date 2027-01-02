#include "pal.h"
#include <stdint.h>

struct entry { uint32_t count; uint64_t saved; };

/* Field stores at constant indices in an arm of an `if` form a run, which
   states each element through the array's contents before it. A store through
   a pointer walked through the array writes an element the run cannot name, so
   it ends the run; the stores after it start another. */
void w_min(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4)
{
    _array struct entry *p = a + 1;
    if (c) {
        a[1].count = 1;
        p[0].saved = 2;
        a[1].count = 3;
    }
}

void w_addr(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4)
{
    _array struct entry *p = &a[1];
    if (c) {
        a[1].count = 1;
        p[0].saved = 2;
        a[1].count = 3;
    }
}

void w_moved(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4)
{
    _array struct entry *p = a;
    if (c) {
        p += 3;
        a[3].count = 1;
        p[0].count = 2;
        a[3].saved = 3;
    }
}

/* The walked pointer writes an element the run wrote, which is then read. */
void r_walk(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[2].count == 7))
{
    _array struct entry *p = a + 1;
    if (c) {
        a[1].count = 1;
        p[0].count = 7;
        a[2].count = a[1].count;
    }
}

/* It writes an element the run has not written, which is then read. */
void r_walk_ahead(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[3].count == 9))
{
    _array struct entry *p = a + 1;
    if (c) {
        a[1].count = 1;
        p[1].count = 9;
        a[3].count = a[2].count;
    }
}

/* It writes another field of an element the run then stores to again. */
void r_walk_store(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[2].count == 3 && a[2].saved == 5))
{
    _array struct entry *p = a + 2;
    if (c) {
        a[2].count = 1;
        p[0].saved = 5;
        a[2].count = 3;
    }
}
