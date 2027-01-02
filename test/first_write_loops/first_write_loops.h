#ifndef FIRST_WRITE_LOOPS_H
#define FIRST_WRITE_LOOPS_H

#include "pal.h"

struct P {
    int a;
    int b;
};

int get(void);
int same(int x);

/* Defined in other.c. Each writes its `_out` object and says nothing of the
   value it writes. */
void get_out(_out int *s);
int read_out(_out int *s);
void get_p(_out struct P *p);

#endif
