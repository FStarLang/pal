// A `_refine` on part of a value that a contract holding the value cannot
// state is refused, not dropped (#709).

#include "pal.h"
#include <stddef.h>
#include <stdint.h>

struct _refine(this.n < 5) box { uint32_t n; };
typedef _refine(this[0] < 5) uint32_t row[3];

struct flexible { size_t len; struct box tail[]; };
union _overlay overlay { struct box d; uint32_t z; };
struct rows { row r[2]; };

void flexible_tail(struct flexible *p);
void overlay_member(union overlay *p);
void rows_row(struct rows *p);
