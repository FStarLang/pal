#include "pal.h"

/* #620: a loop that may be left, by any path, before it writes a local is
   not taken to have written it; reading the local after it stays refused. */

int get(void);

/* A `break` before the write. */
int poll_skip(int k)
{
    int s;
    for (;;) {
        if (k)
            break;
        s = get();
        if (s != 1)
            break;
    }
    return s;
}

/* A `continue` before the write: the guard would read `s` unwritten. */
int retry_skip(int k)
{
    int s;
    do {
        if (k)
            continue;
        s = get();
    } while (s == 1);
    return s;
}

/* A nested loop that may not run. */
int nested_maybe(int n, int k)
{
    int s;
    for (;;) {
        while (n > 0) {
            s = get();
            n = n - 1;
        }
        if (k)
            break;
    }
    return s;
}

/* A `goto` out of the loop before the write. */
int goto_skip(int k)
{
    int s;
    for (;;) {
        if (k)
            goto out;
        s = get();
        if (s != 1)
            break;
    }
out:
    return s;
}

/* The guard `first || c` of a `do`/`while` with a `continue` writes the
   local in `c`: not yet translated. */
int guard_writes(void)
{
    int s;
    do {
        s = get();
        if (s == 2)
            continue;
    } while ((s = get()) == 1);
    return s;
}

struct R {
    int a;
    int b;
};

/* A loop that writes only a field leaves the struct partly written, which
   no loop carries yet. */
int retry_member(void)
{
    struct R r;
    do {
        r.a = get();
    } while (r.a == 1);
    return r.a;
}
