#include "pal.h"
#include <stdint.h>

#include <stdbool.h>
#include <stddef.h>
#include <string.h>

/* #673: a call that writes a constant-initialised local array leaves the
   callee's value in it, not the initialiser. */

void fill(_array char *v)
    _requires(v._length == 4)
    _ensures(v._length == 4 && v[0] == 7);

void use(_array const char *v, size_t n)
    _requires(n <= v._length);

void need7(_array const char *v)
    _requires(v._length == 4 && v[0] == 7);

void need0(_array const char *v)
    _requires(v._length == 4 && v[0] == 0);

void set0(_array uint32_t *a)
    _requires(a._length >= 1)
    _ensures(a._length == _old(a._length) && a[0] == 7);

void use32(_array const uint32_t *a, size_t n)
    _requires(a._length == n);

void set1(uint32_t *p)
    _ensures(*p == 7);

struct box { char name[4]; uint32_t n; };

void probe(void)
{
    char buf[4] = {0};
    use(buf, 4);
    need0(buf);
    fill(buf);
    need7(buf);
    fill(buf);
    use(buf, 4);
    _assert(buf[0] == 7);
}

void two(void)
{
    char a[4] = {0};
    char b[4] = {0};
    fill(a);
    need7(a);
    need0(b);
}

void literal(void)
{
    char buf[4] = "abc";
    fill(buf);
    need7(buf);
}

void element(void)
{
    uint32_t buf[4] = {1, 2, 3, 4};
    set1(&buf[1]);
    use32(buf, 4);
    _assert(buf[0] == 1 && buf[1] == 7);
}

void rest(void)
{
    uint32_t buf[4] = {1, 2, 3, 4};
    set0(&buf[1]);
    use32(buf, 4);
    _assert(buf[0] == 1 && buf[1] == 7);
}

void alias(void)
{
    char buf[4] = {0};
    char *p = buf;
    fill(p);
    need7(buf);
    need7(p);
}

void field(void)
{
    struct box b = {{0}, 1};
    fill(b.name);
    need7(b.name);
    _assert(b.n == 1);
}

/* An arm that writes the array only through a call has still written it. */
void arm(bool c)
{
    char buf[4] = {0};
    char other[4] = {0};
    if (c)
        _ensures(c ? buf[0] == 7 : buf[0] == 0)
    {
        fill(buf);
        need0(other);
    }
    if (c)
        need7(buf);
    need0(other);
}

void arm_alias(bool c)
{
    char buf[4] = {0};
    char *p = buf;
    if (c)
        _ensures(c ? buf[0] == 7 : buf[0] == 0)
    {
        fill(p);
    }
    if (c)
        need7(buf);
}

void arm_field(bool c)
{
    struct box b = {{0}, 1};
    if (c)
        _ensures(c ? b.name[0] == 7 : b.name[0] == 0)
    {
        fill(b.name);
    }
    if (c)
        need7(b.name);
}

void arm_scalar(bool c)
{
    uint32_t x = 0;
    uint32_t *p = &x;
    if (c)
        _ensures(c ? x == 7 : x == 0)
    {
        set1(p);
    }
    _assert(c || x == 0);
}

/* A read-only parameter writes nothing: the value stays known. */
void arm_const(bool c)
{
    char buf[4] = {0};
    if (c)
        _ensures(c || !c)
    {
        use(buf, 4);
    }
    need0(buf);
}

void (*const FILL)(_array char *v) = fill;

void arm_indirect(bool c)
{
    char buf[4] = {0};
    if (c)
        _ensures(c ? buf[0] == 7 : buf[0] == 0)
    {
        FILL(buf);
    }
    if (c)
        need7(buf);
}

void cases(int k)
{
    char buf[4] = {0};
    switch (k)
        _ensures(buf[0] == 7)
    {
    case 0: fill(buf); break;
    case 1: buf[0] = 7; break;
    case 2: return;
    default: use(buf, 4); fill(buf); break;
    }
    need7(buf);
}

void loop(void)
{
    char buf[4] = {0};
    for (int i = 0; i < 3; i++)
        _invariant(_live(i) && _live(buf) && 0 <= i && i <= 3)
        _invariant(i == 0 || buf[0] == 7)
    {
        fill(buf);
        need7(buf);
    }
    need7(buf);
}

void jump(bool c)
{
    char buf[4] = {0};
    if (c)
        goto out;
    fill(buf);
out:
    use(buf, 4);
}

void zeroed(void)
{
    char buf[4] = {7, 0, 0, 0};
    memset(buf, 0, 4);
    need0(buf);
    fill(buf);
    need7(buf);
}

/* Must fail: the initialiser's zero is gone after the call. */
void stale_bad(void)
{
    char buf[4] = {0};
    fill(buf);
    need0(buf);
}

/* Must fail: the callee promises nothing about the other elements. */
void unsaid_bad(void)
{
    char buf[4] = {0};
    fill(buf);
    _assert(buf[1] == 0);
}

/* Must fail: the join does not say what the arm left in the array. */
void arm_bad(bool c)
{
    char buf[4] = {0};
    if (c)
        _ensures(c || !c)
    {
        fill(buf);
    }
    need0(buf);
}

void arm_alias_bad(bool c)
{
    char buf[4] = {0};
    char *p = buf;
    if (c)
        _ensures(buf[0] == 0)
    {
        fill(p);
    }
}
