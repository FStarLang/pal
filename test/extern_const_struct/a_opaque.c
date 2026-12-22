/* #608: a declaration in a unit that never completes the struct. */

#include "pal.h"

struct Early;
void touch_early(const struct Early *s);
