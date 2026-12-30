#include "pal.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

// A store to one field of an element of a block `calloc`ed in the same
// function keeps the other fields, and a loop that makes such stores carries
// the block in its invariant.

struct s { int32_t a; int32_t b; };
struct in { int32_t x; int32_t y; };
struct outer { bool f; uint8_t bytes[3]; struct in in; struct in row[2]; };

void set_b(struct s *p) _ensures(p->b == 3 && p->a == _old(p->a)) { p->b = 3; }

void inc(int32_t *x) _requires(*x < 100) _ensures(*x == _old(*x) + 1) { *x += 1; }

void spellings(void)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    p[1].b = 7;
    p->b = 5;
    (p + 2)->a = 1;
    _assert(p[1].b == 7 && p[0].b == 5);
    _assert(p[2].a == 1);
    free(p);
}

void other_field_zero(void)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    p[1].b = 7;
    p[1].b += 2;
    int32_t x = p[1].b;
    _assert(x == 9 && p[1].a == 0);
    _assert(p[3].b == 0);
    free(p);
}

void callees(void)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    set_b(&p[1]);
    set_b(p + 2);
    inc(&p[3].a);
    _assert(p[1].b == 3 && p[1].a == 0);
    _assert(p[2].b == 3 && p[3].a == 1);
    free(p);
}

void nested(void)
{
    struct outer *p = calloc(4, sizeof(struct outer));
    if (p == NULL) return;
    p[1].in.y = 5;
    int32_t x = p[1].in.x;
    _assert(x == 0);
    _assert(p[1].in.y == 5);
    free(p);
}

void array_fields(void)
{
    struct outer *p = calloc(4, sizeof(struct outer));
    if (p == NULL) return;
    p[1].bytes[2] = 6;
    p[1].row[1].x = 7;
    int32_t x = p[1].row[1].x;
    uint8_t b = p[1].bytes[0];
    _assert(x == 7 && b == 0);
    free(p);
}

void variable_index(size_t n, size_t i, int32_t c) _requires(i < n && n < 1000)
{
    struct s *p = calloc(n, sizeof(struct s));
    if (p == NULL) return;
    if (c == 0) { p[i].b = 7; } else { p[i].b = 8; }
    p[i].a = 1;
    free(p);
}

void in_loop(size_t k) _requires(k < 4)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    for (size_t i = 0; i < 4; i++)
        _invariant(i <= 4)
        _invariant(_forall(size_t j, j < i ==> p[j].b == 7))
        _invariant(_forall(size_t j, j < 4 ==> p[j].a == 0))
    {
        p[i].b = 7;
    }
    _assert(p[k].b == 7 && p[k].a == 0);
    free(p);
}

void loop_in_arm(int32_t c)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    if (c == 0) {
        for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { set_b(&p[i]); }
    }
    p[1].a = 2;
    free(p);
}

// Storing the whole element first makes a `malloc`ed one writable by field.
void malloced(int32_t c)
{
    struct s *p = malloc(4 * sizeof(struct s));
    if (p == NULL) return;
    if (c == 0) { p[1] = (struct s){ 1, 2 }; } else { p[1] = (struct s){ 1, 3 }; }
    p[1].b = 7;
    _assert(p[1].b == 7);
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { p[1].b = 8; }
    p[1].a = 2;
    free(p);
}

// Only what every path stored is known to hold a value in the loop.
void one_arm_then_loop(int32_t c)
{
    struct s *p = malloc(4 * sizeof(struct s));
    if (p == NULL) return;
    p[1] = (struct s){ 1, 2 };
    if (c == 0) { p[0] = (struct s){ 1, 2 }; }
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { p[1].b = 8; }
    p[1].a = 1;
    free(p);
}

void switch_then_loop(int32_t c)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    switch (c) _ensures(c == c) {
    case 0: p[1].b = 3; break;
    case 1: p[2].a = 4; break;
    default: break;
    }
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { p[i].b = 8; }
    p[3].a = 1;
    free(p);
}

void other_field_bad(void)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    p[1].b = 7;
    _assert(p[1].a == 7);
    free(p);
}

// The loop changes the block, so it no longer holds only zeros.
void after_loop_bad(void)
{
    struct s *p = calloc(4, sizeof(struct s));
    if (p == NULL) return;
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { p[i].b = 7; }
    _assert(p[1].b == 0);
    free(p);
}
