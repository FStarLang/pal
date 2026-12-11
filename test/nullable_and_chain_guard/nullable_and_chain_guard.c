#include "pal.h"
#include <stdint.h>
#include <stddef.h>

/* `p != NULL && *p != 0 && x != *p` parses as `(A && B) && C`; every read
   of `*p`, including the one in `C`, must happen under the null test. */
int cas_mismatch(_nullable uint64_t *cas, uint64_t x) {
    if (cas != NULL && *cas != 0 && x != *cas) {
        return 1;
    }
    return 0;
}

int either_null_or_zero(_nullable uint64_t *p, uint64_t x) {
    return p == NULL || *p == 0 || *p == x;
}
