/* A function with neither a body nor a contract may write any global: by name,
 * or through a function of this file it calls, by name or through an address
 * it was given. So no fact about a global survives a call to one (#608). The
 * `_bad` functions must fail (expected-verification-failures.txt). */

#include "shared.h"
#include "vendor.h"
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <strings.h>

int32_t g;
static int32_t s;
const int32_t *gc;                 /* A global pointer to `const`. */
int32_t arr[4];
struct pair { int32_t a; int32_t b; };
struct pair gp;

void touch(void);                  /* e.g. { g = 0; s = 0; } */
void touch_arg(int32_t *p);        /* e.g. { *p = 0; g = 0; } */
void run(void (*cb)(void));        /* e.g. { cb(); } */
struct ops { void (*cb)(void); int32_t n; };
void run_ops(const struct ops *o); /* e.g. { o->cb(); } */
void quiet(void) _ensures(true);   /* A contract: no global is written. */
_pure int32_t peek(const int32_t *p); /* `_pure`: nothing is written. */

void set_s(void)
    _requires(_live(s))
    _ensures(_live(s) && s == 0)
{
    s = 0;
}

void set_gc(void)
    _requires(_live(gc))
    _ensures(_live(gc))
{
    gc = 0;
}

/* The issue's global. */
int32_t direct_bad(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    touch();
    return g;
}

/* Held without `_live`: the global is granted all the same. */
int32_t implicit_bad(void)
    _requires(g == 1)
    _ensures(return == 1)
{
    touch();
    return g;
}

/* Through a body that has no contract either. */
void middle(void)
{
    touch();
}

int32_t middle_bad(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    middle();
    return g;
}

/* A `static` global: `touch` may call `set_s`, or a function it was handed. */
int32_t static_bad(void)
    _requires(_live(s)) _requires(s == 1)
    _ensures(_live(s)) _ensures(return == 1)
{
    touch();
    return s;
}

/* The callback writes `s`; so does one stored in a struct. */
int32_t callback_bad(void)
    _requires(_live(s)) _requires(s == 1)
    _ensures(_live(s)) _ensures(return == 1)
{
    run(set_s);
    return s;
}

int32_t callback_field_bad(void)
    _requires(_live(s)) _requires(s == 1)
    _ensures(_live(s)) _ensures(return == 1)
{
    struct ops o;
    o.cb = set_s;
    o.n = 0;
    run_ops(&o);
    return s;
}

/* An element of a global array, a field of a global struct, with an argument
   the callee owns. */
int32_t array_bad(void)
    _requires(_live(arr)) _requires(arr[1] == 1)
    _ensures(_live(arr)) _ensures(return == 1)
{
    int32_t x = 0;
    touch_arg(&x);
    return arr[1];
}

int32_t field_bad(void)
    _requires(_live(gp)) _requires(gp.a == 1)
    _ensures(_live(gp)) _ensures(return == 1)
{
    touch();
    return gp.a;
}

/* Under a condition. */
int32_t branch_bad(int32_t c)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    if (c > 0)
        touch();
    return g;
}

/* Declared in a header, defined in another file. */
int32_t header_bad(void)
    _requires(_live(shared)) _requires(shared == 1)
    _ensures(_live(shared)) _ensures(return == 1)
{
    notify();
    return shared;
}

/* A function of a system header that is not the C library's. */
int32_t system_header_bad(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    vendor_hook();
    return g;
}

/* What is written again is known again. */
int32_t rewritten(void)
    _requires(_live(g))
    _ensures(_live(g) && g == 2) _ensures(return == 2)
{
    touch();
    g = 2;
    return g;
}

int32_t header_rewritten(void)
    _requires(_live(shared))
    _ensures(_live(shared) && shared == 0)
{
    notify();
    reset_shared();
    return shared;
}

/* A local is not a global. */
int32_t local_kept(void)
    _requires(_live(g))
    _ensures(_live(g)) _ensures(return == 1)
{
    int32_t x = 1;
    touch();
    return x;
}

/* The untaken branch leaves the global alone. */
int32_t branch_kept(int32_t c)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(c > 0 || return == 1)
{
    if (c > 0)
        touch();
    return g;
}

/* A contract says what is written, `_pure` writes nothing, and C fixes what
   `memcpy`, `malloc` and `free` do. */
int32_t contract_kept(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    quiet();
    return g;
}

int32_t pure_kept(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    int32_t x = 3;
    int32_t y = peek(&x);
    return g;
}

int32_t memcpy_kept(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    int32_t a = 1;
    int32_t b = 2;
    memcpy(&a, &b, sizeof a);
    return g;
}

int32_t free_kept(void)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    int32_t *p = malloc(sizeof(int32_t));
    if (p == 0)
        return g;
    free(p);
    return g;
}

/* A library function writes none of the program's globals (C11 7.1.4). */
int32_t library_kept(const char *msg, float x)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    size_t n = strlen(msg);
    float y = fabsf(x);
    return g;
}

/* A function of POSIX's, not of the C library's, even one clang knows. */
int32_t posix_bad(const char *msg)
    _requires(_live(g)) _requires(g == 1)
    _ensures(_live(g)) _ensures(return == 1)
{
    const char *at = index(msg, 'a');
    return g;
}

/* A caller that claims nothing of the globals needs no `_live`. */
int32_t unclaimed(void)
    _ensures(return == 3)
{
    touch();
    run(set_s);
    return 3;
}
