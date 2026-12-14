#include "pal.h"
struct s { int x; int y; };
struct w { struct s a[2]; };
void set(int *q)
{
    *q = 1;
}
void f(struct w *p)
{
    set(&p->a[0].x);
}
void g(struct w *p)
{
    set(&p->a[1].y);
}
void h(struct w *p)
{
    int *q = &p->a[0].x;
    set(q);
}
void k(struct w *p)
{
    struct s *e = &p->a[0];
    set(&e->x);
}
