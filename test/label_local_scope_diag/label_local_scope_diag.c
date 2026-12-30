#include "pal.h"
#include <stdint.h>

/* A local declared after a `goto` to a label is in C scope at the label, but
   PAL has ended the labelled block by then and refuses to name it there. It
   must not take the global of the same name instead. */
static const int32_t x = 0;

/* The clause means the local, -5 on two paths. */
int32_t scope_bad(int32_t a)
    _ensures(return > 0)
{
    int32_t r = 0;
    if (a == 0) { r = 1; goto out; }
    int32_t x = -5;
    if (a == 1) { r = x + 7; goto out; }
    r = 3;
out: _ensures(r > 0 && x == 0)
    return r;
}

/* The `return x` after the label reads the local, 5 on the last path. */
int32_t scope_code_bad(int32_t a)
    _ensures(return == 0)
{
    int32_t r = 0;
    if (a == 1) { r = 1; goto out; }
    if (a == 2) { r = 2; goto out; }
    int32_t x = 5;
    r = x;
out: _ensures(r > 0)
    return x;
}

/* The code after `out`, reached from the joined `mid`, reads the local x:
   5 for a = 5. */
int32_t nested_scope_bad(int32_t a)
    _ensures(return == 0)
{
    int32_t r = 0;
    if (a == 1) { r = 1; goto out; }
    if (a == 2) { r = 2; goto mid; }
    if (a == 3) { r = 3; goto mid; }
    int32_t x = 5;
    r = x;
mid: _ensures(r > 0)
    if (a == 7) { r = 7; goto out; }
    r = 4;
out: _ensures(r > 0)
    return x;
}

/* The same, with the local declared in the block of the copied `mid`. */
int32_t nested_decl_bad(int32_t a)
    _ensures(return == 0)
{
    int32_t r = 0;
    if (a == 1) { r = 1; goto out; }
    if (a == 2) { r = 2; goto mid; }
    int32_t x = 5;
    r = x;
mid:
    if (a == 7) { r = 7; goto out; }
    r = 4;
out: _ensures(r > 0)
    return x;
}
