/* #608: a declaration in a unit that never completes the struct. */

#include "pal.h"

struct Later;
void touch_later(const struct Later *s);
