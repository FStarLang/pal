#include "pal.h"
#include <stdlib.h>

void g(_consumes _allocated int *p, int c)
{
    if (c) {
        *p = 1;
        free(p);
    } else {
        free(p);
    }
}

void h(_consumes _allocated int *p, int c)
{
    if (c) {
        free(p);
        return;
    }
    free(p);
}

void k(_consumes _allocated int *p, int c)
{
    switch (c) {
    case 0:
        free(p);
        return;
    default:
        break;
    }
    free(p);
}
