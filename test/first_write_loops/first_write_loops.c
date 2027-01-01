#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include "first_write_loops.h"

/* #620: a local first written in a loop that runs at least once is written
   after it: in a `for (;;)`, by an assignment inside a condition, in a
   `do`/`while` with a `continue`, in a nested loop, through `&x` to an
   `_out` callee, and in a loop with an `_ensures`. Each `_zero_bad` twin
   checks that what is read after the loop is the value written, not the
   placeholder the invariant holds before the first write. */

int poll_for(void)
{
    int status;
    for (;;) {
        status = get();
        if (status != 1)
            break;
    }
    return status;
}

int poll_for_zero_bad(void)
    _ensures(return == 0)
{
    int status;
    for (;;)
        _ensures(status != 1)
    {
        status = get();
        if (status != 1)
            break;
    }
    return status;
}

typedef uint8_t byte_t;

/* A typedef'd byte and a pointer. */
byte_t poll_types(void)
{
    byte_t b;
    const int *p;
    for (;;) {
        b = (byte_t)get();
        p = NULL;
        if (b != 1)
            break;
    }
    return p == NULL ? b : 0;
}

/* The first write inside a condition. */
int poll_expr(void)
{
    int status;
    while (1) {
        if ((status = get()) != 1)
            break;
    }
    return status;
}

int poll_expr_zero_bad(void)
    _ensures(return == 0)
{
    int status;
    while (1)
        _ensures(status != 1)
    {
        if ((status = get()) != 1)
            break;
    }
    return status;
}

/* In the left operand of `&&`, under a cast, with a `continue`. */
int poll_and(int k)
{
    int status;
    while (1) {
        if ((long)(status = get()) != 1 && k)
            break;
        if (k)
            continue;
    }
    return status;
}

/* In an initializer, as an argument, and in a chain of assignments. */
int poll_let(void)
{
    int status;
    int last;
    for (;;) {
        int t = same(last = status = get());
        if (t != 1)
            break;
    }
    return last == status ? status : 0;
}

/* In the condition of a `do`/`while`, which runs at the end of the body. */
int retry_in_cond(void)
{
    int status;
    int tries = 0;
    do {
        tries = 1;
    } while ((status = get()) == 1);
    return tries == 1 ? status : 0;
}

/* A `continue` in a `do`/`while`: its guard `first || status == 1` reads
   `status` only once the body has run. */
int retry_continue(void)
{
    int status;
    do {
        status = get();
        if (status == 2)
            continue;
    } while (status == 1);
    return status;
}

/* The guard's outcome is known after the loop. */
int retry_continue_post(void)
    _ensures(return != 1)
{
    int status;
    do {
        status = get();
        if (status == 2)
            continue;
    } while (status == 1);
    return status;
}

int retry_continue_zero_bad(void)
    _ensures(return == 0)
{
    int status;
    do {
        status = get();
        if (status == 2)
            continue;
    } while (status == 1);
    return status;
}

/* Two locals, both read by the guard. */
int retry_two(int k)
    _ensures(return != 1)
{
    int a;
    int b;
    do {
        a = get();
        b = get();
        if (k)
            continue;
    } while (a == 1 || b == 1);
    return a;
}

int retry_two_bad(int k)
    _ensures(return == 1)
{
    int a;
    int b;
    do {
        a = get();
        b = get();
        if (k)
            continue;
    } while (a == 1 || b == 1);
    return b;
}

#define RETRY(x, e)             \
    do {                        \
        (x) = (e);              \
        if ((x) == 2)           \
            continue;           \
    } while ((x) == 1)

/* The same through a macro, with the local in parentheses. */
int retry_macro(void)
    _ensures(return != 1)
{
    int s;
    RETRY(s, get());
    return s;
}

/* The first write in a nested loop. */
int poll_nested(void)
{
    int status;
    while (1) {
        do {
            status = get();
        } while (status == 1);
        if (status != 2)
            break;
    }
    return status;
}

int poll_nested_zero_bad(void)
    _ensures(return == 0)
{
    int status;
    while (1) {
        do {
            status = get();
        } while (status == 1);
        if (status != 2)
            break;
    }
    return status;
}

/* Three deep, the innermost with a `continue`. */
int poll_deep(void)
{
    int status;
    for (;;) {
        while (1) {
            do {
                status = get();
                if (status == 4)
                    continue;
            } while (status == 1);
            if (status != 2)
                break;
        }
        if (status != 3)
            break;
    }
    return status;
}

/* The first write through `&status` to an `_out` callee. */
int retry_out(void)
{
    int status;
    do {
        get_out(&status);
    } while (status == 1);
    return status;
}

int retry_out_post(void)
    _ensures(return != 1)
{
    int status;
    do {
        get_out(&status);
    } while (status == 1);
    return status;
}

int retry_out_zero_bad(void)
    _ensures(return == 0)
{
    int status;
    do {
        get_out(&status);
    } while (status == 1);
    return status;
}

/* An `_out` call inside a condition. */
int poll_read_out(void)
{
    int s;
    while (1) {
        if (read_out(&s) == 0 && s != 1)
            break;
    }
    return s;
}

/* A struct written whole by an `_out` callee. */
int retry_out_struct(void)
    _ensures(return != 1)
{
    struct P p;
    do {
        get_p(&p);
    } while (p.a == 1);
    return p.a;
}

/* A loop `_ensures` about the local. */
int poll_loop_ens(void)
    _ensures(return != 1)
{
    int status;
    while (1)
        _ensures(status != 1)
    {
        status = get();
        if (status != 1)
            break;
    }
    return status;
}

int poll_loop_ens_bad(void)
{
    int status;
    while (1)
        _ensures(status == 1)
    {
        status = get();
        if (status != 1)
            break;
    }
    return status;
}
