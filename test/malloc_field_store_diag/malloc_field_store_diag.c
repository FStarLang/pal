#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

struct s { int32_t a; int32_t b; };
struct with_ptr { int32_t *p; int32_t n; };

// The element holds no value whose other field the store could keep.
void store(void)
{
    struct s *m = malloc(4 * sizeof(struct s));
    if (m == NULL) return;
    m[1].b = 7;
    free(m);
}

// Another element was stored whole, not this one.
void other_element(void)
{
    struct s *o = malloc(4 * sizeof(struct s));
    if (o == NULL) return;
    o[0] = (struct s){ 1, 2 };
    (o + 1)->b = 7;
    free(o);
}

void in_loop(void)
{
    struct s *l = malloc(4 * sizeof(struct s));
    if (l == NULL) return;
    for (size_t i = 0; i < 4; i++) _invariant(i <= 4) { l[i].b = 7; }
    free(l);
}

// All-zero bytes are not known to represent a null pointer.
void pointer_field(void)
{
    struct with_ptr *z = calloc(4, sizeof(struct with_ptr));
    if (z == NULL) return;
    z[1].n = 7;
    free(z);
}
