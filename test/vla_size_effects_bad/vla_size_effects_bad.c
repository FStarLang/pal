#include "pal.h"
#include <stddef.h>
#include <stdint.h>
#include "vla_size_effects_bad.h"

/* C evaluates the size of a variable-length array where its type is written
 * -- in `sizeof`, a cast, a compound literal, a declaration, a parameter --
 * but PAL translates a type without its sizes, so a size with side effects
 * would be dropped. Each such size is refused. Natively (clang) each claim
 * here is false but `alignof_type`'s (#758). */

int32_t sizeof_type(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)sizeof(int32_t[m++]);
    return m;
}

/* A comma's left operand, which PAL drops when it sees no effect. */
int32_t sizeof_comma(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    return (sizeof(int32_t[m++]), m);
}

/* The step of a `for`. */
int32_t sizeof_for_step(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    for (int32_t i = 0; i < 1; i++, (void)sizeof(int32_t[m++]))
        ;
    return m;
}

/* An operand of variable-length array type is evaluated, effects and all. */
int32_t sizeof_operand(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t b[2][n];
    (void)sizeof(b[m++ % 2]);
    return m;
}

/* C leaves it unspecified whether a size that does not decide the result of
 * `sizeof` is evaluated (C11 6.7.6.2p5); clang does not evaluate it. */
int32_t sizeof_pointer(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n + 1)
{
    int32_t m = n;
    size_t s = sizeof(int32_t(*)[m++]);
    return m + (int32_t)(s - s);
}

/* C does not evaluate the operand of `_Alignof`; it is refused all the same. */
int32_t alignof_type(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)_Alignof(int32_t[m++]);
    return m;
}

int32_t cast_discarded(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)(int32_t(*)[m++])0;
    return m;
}

/* A cast in a condition, whose value is used. */
int32_t cast_condition(int32_t n, int32_t *p)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    if ((int32_t(*)[m++])p == 0)
        return m;
    return m;
}

/* A null pointer constant cast in the condition of `?:`, which PAL folds. */
int32_t cast_conditional(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t r = (int32_t(*)[m++])0 ? 1 : 2;
    return m + r - 2;
}

int32_t cast_typeof(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)(__typeof__(int32_t[m++]) *)0;
    return m;
}

/* An assertion in a size is a statement PAL would drop with it: the false
 * `_assert` would go unchecked. */
int32_t cast_assert(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)(int32_t(*)[(_assert(n > 1000), 1)])0;
    return n;
}

int32_t compound_literal(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)(int32_t(*)[m++]){ 0 };
    return m;
}

int32_t declared_pointer(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t(*q)[m++] = 0;
    (void)q;
    return m;
}

/* Only the outermost size of a local array is translated. */
int32_t declared_inner_size(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t a[2][m++];
    (void)a;
    return m;
}

int32_t declared_typeof(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    __typeof__(int32_t[m++]) a;
    (void)a;
    return m;
}

/* The operand of `typeof` is evaluated when its type is variably modified. */
int32_t declared_typeof_operand(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t b[2][n];
    __typeof__(b[m++ % 2]) *q = 0;
    (void)q;
    return m;
}

/* The size of a function type's result is evaluated, unlike its
 * parameters'. */
int32_t declared_result(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t(*(*fp)(void))[m++] = 0;
    (void)fp;
    return m;
}

/* A `sizeof` in a declared size. */
int32_t declared_size_sizeof(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t(*q)[sizeof(int32_t[m++])] = 0;
    (void)q;
    return m;
}

/* A parameter's size is evaluated on entry (C11 6.9.1p10). */
int32_t parameter(int32_t n, int32_t a[n++])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

/* An inner one too. */
int32_t parameter_rows(int32_t n, int32_t a[][n++])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

int32_t use_header(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    return header_skip(n);
}

/* A parameter's size is evaluated whole on entry, with the `sizeof`, cast or
 * compound literal in it. */
int32_t parameter_sizeof(int32_t n, int32_t a[sizeof(int32_t[n++])])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

int32_t parameter_inner_sizeof(int32_t n, int32_t (*a)[sizeof(int32_t[n++])])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

int32_t parameter_cast(int32_t n, int32_t a[((void)(int32_t(*)[n++])0, 1)])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

int32_t parameter_compound_literal(int32_t n,
                                   int32_t a[((int32_t(*)[n++]){ 0 } == 0) + 1])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

int32_t parameter_typeof(int32_t n, int32_t *p,
                         __typeof__(*(int32_t(*)[n++])p) *q)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)q;
    return n;
}

#ifdef __clang__
int32_t parameter_countof(int32_t n, int32_t a[_Countof(int32_t[n++])])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}
#endif

int32_t parameter_choose(int32_t n,
                         int32_t a[__builtin_choose_expr(1, sizeof(int32_t[n++]), 1)])
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    (void)a;
    return n;
}

/* The effect reaches the caller, whose `x` would be claimed unchanged. */
void parameter_write_through(int32_t *p, int32_t a[sizeof(int32_t[(*p)++])])
    _requires(*p >= 0 && *p < 100)
    _ensures(*p == _old(*p))
{
    (void)a;
}

/* clang evaluates a size under `_Atomic` too. */
int32_t atomic_cast(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)(_Atomic(int32_t(*)[m++]))0;
    return m;
}

int32_t atomic_compound_literal(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)(int32_t(*_Atomic *)[m++]){ 0 };
    return m;
}

/* An array of atomic pointers to arrays. */
int32_t atomic_sizeof_element(int32_t n)
    _requires(n > 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)sizeof(_Atomic(int32_t(*)[m++])[n]);
    return m;
}

int32_t atomic_typeof_cast(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    (void)(__typeof__(_Atomic(int32_t(*)[m++])) *)0;
    return m;
}

int32_t atomic_comma(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    return ((_Atomic(int32_t(*)[m++]))0, m);
}

/* In the outermost size of a local array, which is translated. */
int32_t atomic_in_local_size(int32_t n)
    _requires(n >= 0 && n < 100)
    _ensures(return == n)
{
    int32_t m = n;
    int32_t a[((void)(_Atomic(int32_t(*)[m++]))0, 1)];
    a[0] = 0;
    return m + a[0];
}
