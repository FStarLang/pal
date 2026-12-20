// A field lent to a callee that writes it keeps the struct's ownership
// (#623), and an `_owning _nullable` field owns its pointee while it is not
// null (#624).
#include "pal.h"
#include <stddef.h>

struct s { int *p; int a; };
struct inp { int *q; int n; };
struct o { struct inp i; int c; };
struct n { _owning _nullable int *p; int k; };

void set(int *q) { *q = 1; }
void init(_out int *q) { *q = 1; }
void repoint(int **pp, int *a) { *a = 1; }
void g(int *c, struct inp *i) { *c = 1; i->n = 2; }

void lend(struct s *s) { set(&s->a); }
void lend_out(struct s *s) { init(&s->a); }
// `repoint` may store into `p`, which the ownership is about.
void lend_owned_bad(struct s *s) { repoint(&s->p, &s->a); }
void lend_embedded(struct o *o) { set(&o->i.n); }
void lend_embedded_owned_bad(struct o *o) { repoint(&o->i.q, &o->i.n); }
// The lend of `i` opens `o`'s ownership in the same call.
void lend_beside_open(struct o *o) { g(&o->c, &o->i); }

int peek(const struct n *s)
{
    if (s->p != NULL)
        return *s->p;
    return 0;
}
// No null test.
int peek_bad(const struct n *s) { return *s->p; }
void halve(struct n *s)
{
    if (s->p != NULL)
        *s->p = *s->p / 2;
}
// `*s->p` in a contract says that `s->p` is not null.
void valid_bad(struct n *s) _ensures(*s->p == *s->p) {}
void z_bad(struct n *s) _requires(s->p == NULL) _ensures(*s->p == 7) {}
