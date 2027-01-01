#include "pal.h"
#include <stdint.h>

// A function with no contract may write through its variadic arguments, which
// no specification says (#708).

struct pointer { int32_t *p; };

void on_address(int32_t n, ...);
void on_array(int32_t n, ...);
void on_local(int32_t n, ...);
void on_field(int32_t n, ...);
void on_const_pointer(int32_t n, ...);
void on_conditional(int32_t n, ...);
int32_t reads_them(int32_t n, ...)
{
    __builtin_va_list ap;
    __builtin_va_start(ap, n);
    return n;
}
int printf(const _array char *fmt, ...);
int dprintf(int fd, const _array char *fmt, ...);
__attribute__((format(printf, 1, 2))) void logf_(const _array char *fmt, ...);

void address(void) { int32_t a = 1; on_address(1, &a); _assert(a == 1); }
void array(void) { int32_t a[2] = {1, 2}; on_array(1, a); }
void local_pointer(void) { int32_t a = 1; int32_t *p = &a; on_local(1, p); }
void field(void) { int32_t a = 1; struct pointer s = {&a}; on_field(1, s); }
void to_const_pointer(void) { int32_t a = 1; const int32_t *p = &a; on_const_pointer(1, &p); }
void conditional(int c) { int32_t a = 1; on_conditional(1, c ? &a : 0); }
void body(void) { int32_t a = 1; reads_them(1, &a); }
void count(void) { int a = 1; printf("%d%n", 3, &a); }
void long_count(void) { long a = 1; dprintf(1, "%%%-5ln", &a); }
void unknown_format(const _array char *f) { int a = 1; logf_(f, &a); }

// Pointers to `const` that lead to memory the callee may write (#725).
struct list { const struct list *next; int32_t *p; };
void on_const_behind(int32_t n, ...);
void on_const_local(int32_t n, ...);
void on_const_struct(int32_t n, ...);
void on_list(int32_t n, ...);
void on_const_array(int32_t n, ...);
void on_cast(int32_t n, ...);
void on_integer(int32_t n, ...);
void on_integer_local(int32_t n, ...);
void on_const_void_local(int32_t n, ...);

void const_behind(void) { int32_t a = 1; int32_t *p = &a; int32_t *const *pp = &p; on_const_behind(1, pp); _assert(a == 1); }
void const_local(void) { int32_t a = 1; int32_t *const p = &a; on_const_local(1, &p); _assert(a == 1); }
void const_struct(void) { int32_t a = 1; struct pointer x; x.p = &a; const struct pointer *q = &x; on_const_struct(1, q); _assert(a == 1); }
void list(const struct list *l) { on_list(1, l); }
void const_array(int32_t *const (*q)[2]) { on_const_array(1, q); }
void hidden_by_cast(void) { int32_t a = 1; int32_t *p = &a; on_cast(1, (const void *)&p); _assert(a == 1); }
void integer(void) { int32_t a = 1; on_integer(1, (uintptr_t)&a); _assert(a == 1); }
void integer_local(void) { int32_t a = 1; uintptr_t x; x = (uintptr_t)&a; on_integer_local(1, x + 0); _assert(a == 1); }
void const_void_local(void) { int32_t a = 1; int32_t *p = &a; const void *q = &p; on_const_void_local(1, q); _assert(a == 1); }
