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
void init(_out int *q)
    _ensures(*q == 1)
{
    *q = 1;
}
void out_arg(struct w *p)
{
    init(&p->a[0].x);
}
int get(const int *q)
{
    return *q;
}
int const_arg(struct w *p)
{
    return get(&p->a[1].y);
}
struct m { struct w b[2]; };
void two_levels(struct m *p)
{
    set(&p->b[1].a[0].x);
}
void two_levels_out(struct m *p)
{
    init(&p->b[0].a[1].y);
}
