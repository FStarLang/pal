/* #640: `skip`'s module is named from the file name `stable.c` (see
   expected-verification-failures.txt), not from `src/stable.c`, the path below
   the common ancestor of the inputs. */
#include "../pal.h"

static int skip(int x) _requires(x < 100) _ensures(return == x + 2) { return x + 1; }

int g(int x) _requires(x < 100) _ensures(return == x + 2) { return skip(x); }
