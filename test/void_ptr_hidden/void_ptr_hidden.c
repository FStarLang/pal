#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* #726: calls that hand nothing the caller knows to a function with no
   contract, and ones a contract covers, still go through. */

struct op;
struct ctx { void *p; int32_t n; };

struct op *op_open(void);
void op_use(struct op *o);
void op_show(const struct op *o);
void number(uintptr_t x, size_t n);
void ctx_use(_plain struct ctx *c);

void handle(_plain struct op *o)
{
    int32_t a = 1;
    op_use(o);
    op_use(op_open());
    op_use(NULL);
    _assert(a == 1);
}

void kept_handle(void)
{
    int32_t a = 1;
    struct op *o = op_open();
    op_use(o);
    _assert(a == 1);
}

void read_only(void)
{
    int32_t a = 1;
    op_show((struct op *)&a);
    _assert(a == 1);
}

void numbers(uintptr_t x)
{
    int32_t a = 1;
    uint32_t aligned = (uintptr_t)&a % 4 == 0;
    number(x & 7, sizeof a);
    number(aligned, 0);
    _assert(a == 1);
}

void no_context(void)
{
    int32_t a = 1;
    ctx_use(NULL);
    _assert(a == 1);
}

void op_use_ok(struct op *o) _ensures(true);
void number_ok(uintptr_t x) _ensures(true);
void ctx_use_ok(struct ctx *c) _ensures(true);

void with_contract(void)
{
    int32_t a = 1;
    struct ctx c = {&a, 2};
    op_use_ok((struct op *)&a);
    number_ok((uintptr_t)&a);
    ctx_use_ok(&c);
    _assert(a == 1);
}
