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
