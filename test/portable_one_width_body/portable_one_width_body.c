/* A body that can be translated for one pointer width only: a uint64_t does not
 * convert to a 4-byte pointer. Under `--portable` the 64-bit branch has its
 * translation and the 32-bit one is admitted, so this has to be an error, also
 * when PAL itself runs on a 64-bit host. The struct is what makes the unit's
 * translation depend on the width. */
#include "pal.h"
#include <stdint.h>

struct node {
  struct node *next;
  int tag;
};

_plain struct node *node_at(uint64_t address) { return (struct node *)address; }
