#include "pal.h"
struct in { int *p; int n; };
struct out { struct in i; int m; };
void f(struct out *o)
{
    o->i.n = 1;
}
void g(struct out *o)
{
    struct in *ip = &o->i;
    ip->n = 1;
}
void flat(struct in *p)
{
    p->n = 1;
}
