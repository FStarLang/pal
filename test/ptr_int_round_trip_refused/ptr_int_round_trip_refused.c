// Test: a round trip through an integer narrower than an address (#641), a
// `CONTAINING_RECORD` offset in one (#642), and a round trip into another
// address space are refused, and an array operand is refused as before. A `_BitInt(33)` is stored in 64 bits but keeps 33
// (guarded for C compilers without `_BitInt`); `node` is at offset 256, which
// `uint8_t` truncates to 0; address space 257 is %fs-relative on x86-64.

#include "pal.h"
#include <stdint.h>

struct inner { int32_t marker; };
struct far { char pad[256]; struct inner node; };

#ifdef __BITINT_MAXWIDTH__
int bitint_bad(int *p)
    _requires(*p == 1)
    _ensures(return == 1)
{
    return *(int *)(unsigned _BitInt(33))p;
}
#endif

void narrow_offset_bad(struct far *f)
{
    struct far *p = (struct far *)((char *)&f->node -
                                   (uint8_t)&((struct far *)0)->node);
    _assert(p == f);
}

int fs_segment_bad(int *p)
    _requires(*p == 1)
    _ensures(return == 1)
{
    return *(int __attribute__((address_space(257))) *)(uintptr_t)p;
}

int array_operand(void)
    _ensures(return == 7)
{
    int a[2] = {7, 8};
    return *(int *)(uintptr_t)a;
}
