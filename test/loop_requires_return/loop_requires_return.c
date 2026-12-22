// A `return` or `goto` out of a loop with `_requires`/`_ensures` frees the
// loop's ghost `break` flag (#619).
#include "pal.h"
#include <stdint.h>

uint32_t early_return(uint32_t n)
  _ensures(return <= n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant(_live(i) && i <= n)
    _requires(i != 7)
    _ensures(i == 7)
  {
    if (i == 5)
      return i;
    i++;
    if (i == 7)
      break;
  }
  return i;
}

uint32_t early_goto(uint32_t n)
  _ensures(return <= n)
{
  uint32_t i = 0;
  uint32_t r = 0;
  while (i < n)
    _invariant(_live(i) && _live(r) && i <= n)
    _requires(i != 7)
    _ensures(i == 7)
  {
    if (i == 5) {
      r = i;
      goto out;
    }
    i++;
    if (i == 7)
      break;
  }
  r = i;
out: _ensures(_live(r) && r <= n)
  return r;
}

void early_goto_void(uint32_t n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant(_live(i) && i <= n)
    _requires(i != 7)
    _ensures(i == 7)
  {
    if (i == 5)
      goto out;
    i++;
    if (i == 7)
      break;
  }
  i = 0;
out:;
}

// Both loops' flags are freed.
uint32_t nested_return(uint32_t n)
  _ensures(return <= n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant(_live(i) && i <= n)
    _requires(i != 7)
    _ensures(i == 7)
  {
    uint32_t k = 0;
    while (k < n)
      _invariant(_live(k) && k <= n)
      _requires(k != 3)
      _ensures(k == 3)
    {
      if (k == 5)
        return k;
      k++;
      if (k == 3)
        break;
    }
    i++;
    if (i == 7)
      break;
  }
  return i;
}

// The first loop's flag is already freed when the second loop returns.
uint32_t seq_return(uint32_t n)
  _ensures(return <= n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant(_live(i) && i <= n)
    _requires(i != 7)
    _ensures(i == 7)
  {
    i++;
    if (i == 7)
      break;
  }
  uint32_t j = 0;
  while (j < n)
    _invariant(_live(i) && _live(j) && j <= n)
    _requires(j != 3)
    _ensures(j == 3)
  {
    if (j == 2)
      return j;
    j++;
    if (j == 3)
      break;
  }
  return j;
}

// Must fail: the returned value breaks the function's `_ensures`.
uint32_t early_return_bad(uint32_t n)
  _requires(n > 0)
  _ensures(return < n)
{
  uint32_t i = 0;
  while (i < n)
    _invariant(_live(i) && i <= n)
    _requires(i != 7)
    _ensures(i == 7)
  {
    if (i == 5)
      return n;
    i++;
    if (i == 7)
      break;
  }
  return 0;
}
