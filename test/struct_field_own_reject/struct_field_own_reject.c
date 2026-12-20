// `_owning _nullable` is refused on a field that cannot own one object, and
// `_old` of what such a field points at is refused in a contract (#624).
#include "pal.h"
#include <stddef.h>

struct arr { _owning _nullable _array int *p; size_t n; };
struct vp { _owning _nullable void *p; int k; };
struct cr { _owning _nullable _core_ref int *p; int k; };
struct _plain pl { _owning _nullable int *p; int k; };
struct np { _owning int *p; int k; };
struct node { _owning _nullable struct node *next; int v; };
struct n { _owning _nullable int *p; int k; };

int use(struct arr *a, struct vp *b, struct cr *c, struct pl *d, struct np *e, struct node *f)
{
    return 0;
}

void hp(struct n *s) _ensures(*s->p == _old(*s->p));
void exploit_old(struct n *s) _requires(s->p == NULL) _ensures(0 == 1) { hp(s); }
