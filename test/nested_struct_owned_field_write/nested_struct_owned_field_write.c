#include "pal.h"
struct in { int *p; int n; };
struct out { struct in i; int m; };
void f(struct out *o)
    _ensures(o->i.n == 1 && o->m == _old(o->m) && *o->i.p == _old(*o->i.p))
{
    o->i.n = 1;
}
void g(struct out *o)
    _ensures(o->i.n == 1 && *o->i.p == _old(*o->i.p))
{
    struct in *ip = &o->i;
    ip->n = 1;
}
void flat(struct in *p)
    _ensures(p->n == 1 && *p->p == _old(*p->p))
{
    p->n = 1;
}
int read_after(struct out *o)
    _ensures(return == _old(*o->i.p) && o->i.n == 2)
{
    o->i.n = 2;
    o->m = 3;
    return *o->i.p;
}
struct mid { struct in i; int k; };
struct top { struct mid md; int m; };
void deep(struct top *t)
    _ensures(t->md.i.n == 4 && t->md.k == 5 && *t->md.i.p == _old(*t->md.i.p))
{
    t->md.i.n = 4;
    t->md.k = 5;
}
