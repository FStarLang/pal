#include "pal.h"
#include <stdint.h>

/* Long runs of field stores at constant indices in an arm of an `if`: each
   element is stated through the array's contents before the run, so the
   contents do not double with each store. */

struct entry { uint32_t count; uint64_t saved; };
struct table { uint32_t n; struct entry t[16]; };

/* Each store reads the element the previous one wrote. */
void init_chain(_array struct entry *a, int c)
    _requires(a._length == 14)
    _ensures(a._length == 14 && (c != 0 ==> a[13].count == 14))
{
    if (c) {
        a[0].count = 1;
        a[1].count = a[0].count + 1;
        a[2].count = a[1].count + 1;
        a[3].count = a[2].count + 1;
        a[4].count = a[3].count + 1;
        a[5].count = a[4].count + 1;
        a[6].count = a[5].count + 1;
        a[7].count = a[6].count + 1;
        a[8].count = a[7].count + 1;
        a[9].count = a[8].count + 1;
        a[10].count = a[9].count + 1;
        a[11].count = a[10].count + 1;
        a[12].count = a[11].count + 1;
        a[13].count = a[12].count + 1;
    }
}

/* An array field of a struct reached through a pointer: the field is put
   back after each store and focused again for the next. */
void init_field(struct table *s, int c)
    _ensures(c != 0 ==> s->t[0].count == 1 && s->t[15].count == 16)
    _ensures(s->n == _old(s->n))
{
    if (c) {
        s->t[0].count = 1;
        s->t[1].count = 2;
        s->t[2].count = 3;
        s->t[3].count = 4;
        s->t[4].count = 5;
        s->t[5].count = 6;
        s->t[6].count = 7;
        s->t[7].count = 8;
        s->t[8].count = 9;
        s->t[9].count = 10;
        s->t[10].count = 11;
        s->t[11].count = 12;
        s->t[12].count = 13;
        s->t[13].count = 14;
        s->t[14].count = 15;
        s->t[15].count = 16;
    }
}
