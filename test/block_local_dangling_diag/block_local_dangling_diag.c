#include "pal.h"

// The lifetime of a block's local ends with the block (C11 6.2.4p6), so a
// pointer to it may not be used after that, however control leaves the block.

int get(int *p) _ensures(return == *p) _ensures(*p == _old(*p));

int read_after(void) _ensures(return == 1) {
  int *q;
  {
    int x = 1;
    q = &x;
  }
  return *q;
}

void write_after(void) {
  int *q;
  {
    int w = 1;
    q = &w;
  }
  *q = 2;
}

int read_after_goto(int c) _ensures(return == 1) {
  int *q;
  {
    int g = 1;
    q = &g;
    if (c)
      goto out;
  }
out:
  return *q;
}

int read_in_sibling(void) _ensures(return == 1) {
  int *q;
  int r;
  {
    int s = 1;
    q = &s;
  }
  {
    int s = 5;
    r = *q;
  }
  return r;
}

int read_after_switch(int c) _ensures(return == 1) {
  int *q;
  switch (c) {
  default: {
    int d = 1;
    q = &d;
  }
  }
  return *q;
}

int call_after(void) _ensures(return == 1) {
  int *q;
  {
    int a = 1;
    q = &a;
  }
  return get(q);
}

struct pair {
  int fst;
  int snd;
};

int field_after(void) _ensures(return == 1) {
  struct pair *q;
  {
    struct pair t = {1, 2};
    q = &t;
  }
  return q->fst;
}

int literal_after(void) _ensures(return == 1) {
  int *q;
  {
    q = &(int){1};
  }
  return *q;
}
