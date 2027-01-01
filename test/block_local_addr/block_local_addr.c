#include "pal.h"

// Locals whose address is taken end with their block, on every way out of it.

void inc(int *p) _requires(*p < 100) _ensures(*p == _old(*p) + 1);

int siblings(void) _ensures(return == 2) {
  int r;
  {
    int x = 1;
    int *p = &x;
    *p = 2;
    r = x;
  }
  {
    int x = 4;
    inc(&x);
  }
  return r;
}

int leave_by_goto(int c) _ensures(return == 2) {
  int r = 0;
  {
    int a = 1;
    {
      int b = 1;
      inc(&b);
      r = b;
      if (c)
        goto out;
    }
    inc(&a);
    r = a;
  }
out:
  return r;
}

int leave_by_return(int c) _ensures(return == 2) {
  {
    int x = 1;
    inc(&x);
    if (c)
      return x;
  }
  return 2;
}

int leave_loop(int c) _ensures(return == 0) {
  for (int i = 0; i < 3; i++)
    _invariant(_live(i) && i >= 0 && i <= 3) {
      int k = 0;
      {
        int x = 1;
        inc(&x);
        if (c == 1)
          continue;
        if (c == 2)
          break;
        if (c == 3)
          return 0;
      }
      inc(&k);
    }
  return 0;
}

int switch_blocks(int c) _ensures(return == 2) {
  int r = 2;
  switch (c) _ensures(r == 2) {
    case 1: {
      int x = 1;
      inc(&x);
      r = x;
      break;
    }
    case 2: {
      int x = 1;
      inc(&x);
      r = x;
    }
    case 3:
      r = 2;
      break;
    default: {
      int y = 1;
      inc(&y);
      r = y;
    }
  }
  return r;
}

int for_header(void) _ensures(return == 3) {
  int r = 0;
  for (int i = 0; i < 3; inc(&i))
    _invariant(_live(r) && _live(i) && r == i && i >= 0 && i <= 3) {
      r = r + 1;
    }
  return r;
}

struct pair {
  int fst;
  int snd;
};

int aggregates(int c) _ensures(return == 7) {
  int r;
  {
    struct pair t = {1, 4};
    int a[2] = {1, 2};
    inc(&t.snd);
    inc(&a[0]);
    r = t.snd + a[0];
  }
  {
    struct pair half;
    half.fst = 1;
    if (c)
      inc(&half.fst);
  }
  return r;
}

int literal(void) _ensures(return == 2) {
  int r;
  {
    int *p = &(int){1};
    inc(p);
    r = *p;
  }
  return r;
}
