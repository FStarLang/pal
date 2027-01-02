#include "pal.h"
#include <stddef.h>
#include <stdint.h>

struct entry { uint32_t count; uint64_t saved; };
struct table { uint32_t n; struct entry t[16]; };

/* #613: sixteen field stores in an arm of an `if`. Each used to double the
   array's contents, as the element written back is built from the old one,
   and the contents were never renamed in an arm that is joined. */
void init_if(_array struct entry *a, int c)
    _requires(a._length == 16)
    _ensures(a._length == 16 && (c != 0 ==> a[15].count == 0))
{
    if (c) {
        a[0].count = 0;
        a[1].count = 0;
        a[2].count = 0;
        a[3].count = 0;
        a[4].count = 0;
        a[5].count = 0;
        a[6].count = 0;
        a[7].count = 0;
        a[8].count = 0;
        a[9].count = 0;
        a[10].count = 0;
        a[11].count = 0;
        a[12].count = 0;
        a[13].count = 0;
        a[14].count = 0;
        a[15].count = 0;
    }
}

/* Outside an arm too, an array field is put back after each store. */
void init_field_top(struct table *s)
    _ensures(s->t[0].count == 1 && s->t[11].count == 12)
{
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
}

/* A local array, with the stores in the `else` arm and a read among them. */
uint32_t init_local(int c)
    _ensures(return == 5)
{
    struct entry buf[4] = {0};
    if (c) {
        buf[0].count = 1;
    } else {
        buf[0].count = 5;
        buf[1].count = 2;
        buf[3].count = buf[0].count;
    }
    return c ? 5 : buf[3].count;
}

/* `$unfold-uninit` and `$fold` between stores end the run too; on an array of
   values the element is not opened, and its fields are stored as any other. */
void init_unfold(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[1].count == 5 && a[1].saved == 3))
{
    if (c) {
        a[0].count = 1;
        struct entry *q = &a[1];
        _ghost_stmt($unfold-uninit(struct entry) $(q));
        a[1].count = 2;
        a[1].saved = 3;
        _ghost_stmt($fold(struct entry) $(q) _ _);
        a[0].saved = 4;
        a[1].count = 5;
    }
}

void touch_all(_array struct entry *a)
    _requires(a._length == 4)
    _ensures(a._length == 4 && a[1].count == 8)
{
    a[1].count = 8;
}

/* A call given the whole array may write any element, so it ends the run:
   the read after it sees what the callee wrote. */
void init_call(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[2].count == 8))
{
    if (c) {
        a[1].count = 1;
        touch_all(a);
        a[2].count = a[1].count;
    }
}

/* Must fail: the arm writes `a[4]` last, not `a[5]`. */
void init_if_bad(_array struct entry *a, int c)
    _requires(a._length == 8)
    _ensures(a._length == 8 && (c != 0 ==> a[5].count == 0))
{
    if (c) {
        a[0].count = 0;
        a[1].count = 0;
        a[2].count = 0;
        a[3].count = 0;
        a[4].count = 0;
    }
}

/* Must fail: the second store to `a[1]` replaces the first. */
void init_pairs_bad(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[1].count == 1))
{
    if (c) {
        a[0].count = 0;
        a[1].count = 1;
        a[2].count = 2;
        a[1].count = 3;
    }
}

/* Must fail: the `else` arm does not write `a[1]`. */
void init_join_bad(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && a[1].count == 2)
{
    if (c) {
        a[0].count = 1;
        a[1].count = 2;
        a[2].count = 3;
    } else {
        a[0].count = 7;
    }
    a[3].saved = 9;
}

/* Must fail: the store at `i` may have replaced `a[0]`. */
void init_index_bad(_array struct entry *a, int c, size_t i)
    _requires(a._length == 4 && i < 4)
    _ensures(a._length == 4 && (c != 0 ==> a[0].count == 1))
{
    if (c) {
        a[0].count = 1;
        a[1].count = 2;
        a[i].count = 5;
        a[2].count = 3;
    }
}

/* Must fail: an element of an array field keeps the last value stored. */
void init_field_bad(struct table *s, int c)
    _ensures(c != 0 ==> s->t[2].count == 3)
{
    if (c) {
        s->t[1].count = 2;
        s->t[2].count = 3;
        s->t[3].count = 4;
        s->t[2].count = 0;
    }
}

/* Must fail: the read in the second store sees the first. */
void init_read_bad(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && (c != 0 ==> a[1].saved == 0))
{
    if (c) {
        a[0].count = 1;
        a[1].count = 2;
        a[1].saved = a[1].count;
        a[2].count = 3;
    }
}
