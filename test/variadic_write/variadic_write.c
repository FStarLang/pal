#include "pal.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Variadic arguments the callee cannot write through, or whose callee has a
// contract, leave the caller's memory unchanged (#708).

struct value { int32_t n; };
struct node { const struct node *next; const int32_t *n; };

void silent(int32_t n, ...);
void contract(int32_t n, ...) _ensures(true);
int32_t body(int32_t n, ...) { return n; }
int printf(const _array char *fmt, ...);
__attribute__((format(printf, 1, 2))) void log_msg(const _array char *fmt, ...);

void with_contract(void)
{
    int32_t a = 1;
    contract(1, &a);
    _assert(a == 1);
}

void with_body(void)
{
    int32_t a = 1;
    body(1, &a);
    _assert(a == 1);
}

void nothing_writable(void)
{
    int32_t a = 1;
    struct value s = {2};
    silent(1, (const int32_t *)&a, NULL, "text", a, 1.5, s);
    _assert(a == 1);
    _assert(s.n == 2);
}

// Every pointer that can be reached is to `const` (#725).
void const_all_the_way(const struct node *l)
{
    int32_t a = 1;
    const int32_t *const p = &a;
    const void *q = &p;
    silent(1, &p, l, (const void *)&p, (uintptr_t)(const int32_t *)&a, q);
    _assert(a == 1);
}

void null_of_any_type(void)
{
    silent(1, (int32_t *)0, (struct value *)NULL, (int32_t **)(void *)0);
}

void printf_reads(void)
{
    int32_t a = 1;
    char b[4] = {0};
    printf("%s %p %5.2f%%n %-*d\n", b, (void *)&a, 1.0, 3, a);
    log_msg("%s", b);
    _assert(a == 1);
}
