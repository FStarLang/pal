#include "pal.h"
#include <stdint.h>

/* Variable-length array sizes PAL keeps accepting (#758): sizes without side
 * effects, sizes C does not evaluate, and the outermost size of a local
 * array, whose effects it translates. Each `_bad` twin makes the claim that
 * the code, run natively, refutes (see native-check.c). */

/* Sizes without side effects, in type names C evaluates. */
int32_t pure_sizes(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t a[m];
    (void)sizeof(int32_t[m]);
    (void)sizeof(a);
    (void)_Alignof(int32_t[m]);
    (void)(int32_t(*)[m])0;
    a[0] = m;
    return a[0];
}

int32_t pure_sizes_bad(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n + 1)
{
    int32_t m = n;
    int32_t a[m];
    (void)sizeof(int32_t[m]);
    (void)sizeof(a);
    (void)_Alignof(int32_t[m]);
    (void)(int32_t(*)[m])0;
    a[0] = m;
    return a[0];
}

/* An operand that is not a variable-length array is not evaluated. */
int32_t unevaluated_operand(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t a[n];
    (void)sizeof(a[m++]);
    return m;
}

int32_t unevaluated_operand_bad(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n + 1)
{
    int32_t m = n;
    int32_t a[n];
    (void)sizeof(a[m++]);
    return m;
}

/* Nor are the sizes of a function type's parameters. */
int32_t parameter_of_type(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    void (*fp)(int32_t(*a)[m++]) = 0;
    (void)fp;
    return m;
}

int32_t parameter_of_type_bad(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n + 1)
{
    int32_t m = n;
    void (*fp)(int32_t(*a)[m++]) = 0;
    (void)fp;
    return m;
}

/* Nor those of a function declaration's parameters: only a definition's are
 * evaluated, on entry. */
int32_t declared_only(int32_t n, int32_t a[n++]);

int32_t parameter(int32_t n, int32_t a[n])
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

/* The outermost size of a local array is evaluated where the array is
 * declared, and PAL translates it there. */
int32_t local_array(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n + 1)
{
    int32_t m = n;
    int32_t a[m++];
    a[0] = m;
    return a[0];
}

int32_t local_array_bad(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t a[m++];
    a[0] = m;
    return a[0];
}

/* `sizeof`s of variable-length arrays nested 32 deep, as macros may write
 * them: checking them for effects takes time linear in the depth. */
#define NEST1(x) sizeof(uint8_t[x])
#define NEST2(x) NEST1(NEST1(x))
#define NEST4(x) NEST2(NEST2(x))
#define NEST8(x) NEST4(NEST4(x))
#define NEST16(x) NEST8(NEST8(x))
#define NEST32(x) NEST16(NEST16(x))

int32_t nested_sizes(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    (void)NEST32(n);
    return n;
}
