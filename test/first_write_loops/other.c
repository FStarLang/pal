#include "first_write_loops.h"

int same(int x)
{
    return x;
}

void get_out(_out int *s)
{
    *s = get();
}

int read_out(_out int *s)
{
    *s = get();
    return get();
}

void get_p(_out struct P *p)
{
    *p = (struct P){ 0, 0 };
    p->a = get();
}
