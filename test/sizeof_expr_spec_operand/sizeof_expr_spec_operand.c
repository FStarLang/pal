#include "pal.h"
#include <stdint.h>

/*
 * Negative for `sizeof(<expression>)` in an annotation: the operand must be a
 * variable, member, subscript or dereference. PAL's own typing of other
 * expressions is not C's -- it does not promote `uint8_t + uint8_t` to `int`,
 * and it types `!a` as `bool` -- so each assertion below, false in C (where
 * the sizes are 4), would otherwise verify.
 */

struct s {
	uint8_t a;
	uint8_t b;
};

void promoted(struct s *p)
{
	_assert(sizeof(p->a + p->b) == 1);
}

void negated(struct s *p)
{
	_assert(sizeof(!p->a) == 1);
}
