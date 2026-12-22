#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct entry { uint32_t count; uint64_t saved; };
struct S { uint32_t n; uint32_t t[4]; };

/* #613: each store used to double the array's contents term. */
void init(_array struct entry *a)
    _requires(a._length == 16)
    _ensures(a._length == 16 && _forall(size_t k, k < 16 ==> a[k].count == 0))
{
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

/* The same after an early return: the rest is a tail arm, with no join. */
void init_after_return(_array struct entry *a, int c)
    _requires(a._length == 16)
    _ensures(a._length == 16)
{
    if (c)
        return;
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

/* Writes in an arm of `if`, `?:`, `&&` or `||` get no fresh name: it would
   not survive the join. */
void init_some(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && a[1].count == 2 && a[2].count == 3)
{
    a[1].count = 2;
    if (c) {
        a[0].count = 1;
    }
    a[2].count = 3;
}

uint32_t cond_some(_array struct entry *a, int c)
    _requires(a._length == 4)
    _ensures(a._length == 4 && a[1].count == 2)
{
    uint32_t r = c ? (a[0].count = 1) : 0;
    a[1].count = 2;
    return r;
}

bool andor(_array struct entry *a, bool c, bool d)
    _requires(a._length == 4)
    _ensures(a._length == 4 && a[2].count == 5 && a[3].count == 6)
{
    a[2].count = 5;
    bool r = c && (a[0].count = 1) != 0;
    bool s = d || (a[1].count = 2) != 0;
    a[3].count = 6;
    return r && s;
}

void use(_array uint32_t *a, size_t n)
    _requires(a._length == n)
    _ensures(a._length == n);

void any(_array uint32_t *a)
    _ensures(a._length == _old(a._length));

void set0(_array uint32_t *a)
    _requires(a._length >= 1)
    _ensures(a._length == _old(a._length) && a[0] == 7);

/* #622: `&x[0]` is the whole array, `&x[k]` the part from `k` on. */
void f_local(void)
{
    uint32_t buf[4] = {0};
    use(&buf[0], 4);
}

void f_field(struct S *s)
{
    use(&s->t[0], 4);
}

void local_rest(void)
{
    uint32_t buf[4] = {1, 2, 3, 4};
    set0(&buf[1]);
    _assert(buf[0] == 1 && buf[1] == 7);
}

void field_rest(struct S *s)
    _ensures(s->t[2] == 7)
{
    set0(&s->t[2]);
}

void written_rest(size_t i)
    _requires(i < 4)
{
    uint32_t buf[4];
    buf[0] = 1;
    buf[1] = 2;
    buf[2] = 3;
    buf[3] = 4;
    use(&buf[i], 4 - i);
    buf[0] = 5;
}

/* Must fail: the callee's first element is the caller's second. */
void wrong_index_bad(void)
{
    uint32_t buf[4] = {1, 2, 3, 4};
    set0(&buf[1]);
    _assert(buf[0] == 7);
}

/* Must fail: lent from past the end. */
void past_end_bad(void)
{
    uint32_t buf[4] = {0};
    any(&buf[5]);
}

void var_past_end_bad(size_t i)
    _requires(i < 100)
{
    uint32_t buf[4] = {0};
    any(&buf[i]);
}

/* Must fail: `s->m[1]` is a row, not an array object, and the callee may
   change `s->m[1][2]`. */
struct PM { uint32_t *m[2][4]; };

void usep(_array uint32_t **a, size_t n)
    _requires(a._length == n)
    _ensures(a._length == n);

void row_bad(struct PM *s)
    _requires(_inline_pulse(exists* (xs: Seq.seq ptr). array_pts_to ptr_repr 8 (SizeT.v ptr_alignof) (Seq.index val_s.fld_m 1) 1.0R xs ** pure (Seq.length xs == 4)))
    _ensures(s->m[1][2] == _old(s->m[1][2]))
    _ensures(_inline_pulse(exists* (xs: Seq.seq ptr). array_pts_to ptr_repr 8 (SizeT.v ptr_alignof) (Seq.index val_s.fld_m 1) 1.0R xs))
{
    usep(&s->m[1][2], 2);
}
