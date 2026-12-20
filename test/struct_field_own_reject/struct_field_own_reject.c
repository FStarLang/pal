// `_owning _nullable` is refused on a field that cannot own one object (#624).
#include "pal.h"
#include <stddef.h>

struct arr { _owning _nullable _array int *p; size_t n; };
struct vp { _owning _nullable void *p; int k; };
struct cr { _owning _nullable _core_ref int *p; int k; };
struct _plain pl { _owning _nullable int *p; int k; };
struct np { _owning int *p; int k; };
struct node { _owning _nullable struct node *next; int v; };

int use(struct arr *a, struct vp *b, struct cr *c, struct pl *d, struct np *e, struct node *f)
{
    return 0;
}
