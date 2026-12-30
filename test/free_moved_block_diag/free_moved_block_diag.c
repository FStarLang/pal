#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

// `free(b)` is refused once `b` may no longer hold the start of its block
// (#703).

struct cell
{
    int32_t *buf;
};

static void clear(int32_t **p)
{
    *p = 0;
}

void post_increment(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b++;
    free(b);
}

void pre_decrement(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    --b;
    free(b);
}

void inside_expression(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *c = b++;
    free(b);
}

void add_assign(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b += 1;
    free(b);
}

void sub_assign(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b -= 1;
    free(b);
}

void null(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b = 0;
    free(b);
}

void other_pointer(int32_t *o)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b = o;
    free(b);
}

void in_loop(int32_t n)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    for (int32_t i = 0; i < n; i++)
        _invariant(_live(i))
        _invariant(_live(b))
    {
        b = 0;
    }
    free(b);
}

void in_if_arm(int32_t n)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    if (n)
        b++;
    free(b);
}

void in_switch_case(int32_t n)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    switch (n)
    {
    case 1:
        b = 0;
        break;
    default:
        break;
    }
    free(b);
}

void in_and_operand(int32_t n)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    _Bool z = n && b++;
    free(b);
}

void before_goto_label(int32_t n)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    if (n)
        goto out;
    b++;
out:
    free(b);
}

void by_callee(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    clear(&b);
    free(b);
}

void alias_moved(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *c = b;
    c++;
    free(c);
}

void field_moved(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    struct cell h;
    h.buf = b;
    h.buf++;
    free(h.buf);
}

void parameter_moved(_consumes _allocated int32_t *b)
{
    b++;
    free(b);
}

void two_names(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    int32_t *c = b;
    free(c);
    free(b);
}

// A null test of a pointer that has changed says nothing about the block.
void test_after_change(void)
{
    int32_t *b = malloc(sizeof(int32_t));
    b = 0;
    if (b)
        free(b);
}

// A read is through the pointer as it is now, not through the block.
void read_after_move(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (!b)
        return;
    b[0] = 1;
    int32_t *c = b;
    b++;
    int32_t x = *b;
    free(c);
}
