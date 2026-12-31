// Each body breaks a refinement that its contract states (#709).

#include "pal.h"
#include <stddef.h>
#include <stdint.h>

typedef _refine(this < 5) uint32_t small;
struct _refine(this.n < 5) box { uint32_t n; };
struct _refine(this.lo <= this.hi) range { uint32_t lo; uint32_t hi; };

struct scalars { small a[2]; };
struct boxes { struct box a[2]; };
struct ranges { struct range a[2]; };
struct grid { struct box a[2][3]; };
struct nested { struct boxes b[2]; };
struct outer { uint32_t id; struct boxes in; };

void scalars_write(struct scalars *p) { p->a[0] = 100; }
void boxes_write(struct boxes *p) { p->a[0].n = 100; }
void ranges_write(struct ranges *p) { p->a[0].lo = 9; p->a[0].hi = 7; }
void grid_write(struct grid *p) { p->a[1][2].n = 100; }
void nested_write(struct nested *p) { p->b[1].a[0].n = 100; }
void outer_write(struct outer *p) { p->in.a[0].n = 100; }
struct boxes boxes_return(void) { struct boxes b = {{{1}, {100}}}; return b; }

void boxes_take(struct boxes *p);
void boxes_call(void) {
  struct boxes b = {{{1}, {100}}};
  boxes_take(&b);
}

struct tagged { union { struct box d; uint32_t z; } u; };
union either { struct box d; uint32_t z; };
void tagged_box(struct tagged *p) { p->u.d = (struct box){100}; }
void either_box(union either *p) { p->d = (struct box){100}; }

struct box g_box;
small g_small;
_refine(this < 5) uint32_t g_scalar;
struct range g_range;
small g_array[3];
struct boxes g_boxes;
void g_box_write(void) _requires(_live(g_box)) _ensures(_live(g_box)) { g_box.n = 100; }
void g_small_write(void) _requires(_live(g_small)) _ensures(_live(g_small)) { g_small = 100; }
void g_scalar_write(void) _requires(_live(g_scalar)) _ensures(_live(g_scalar)) { g_scalar = 100; }
void g_range_write(void) _requires(_live(g_range)) _ensures(_live(g_range)) { g_range.lo = 9; g_range.hi = 7; }
void g_array_write(void) _requires(_live(g_array)) _ensures(_live(g_array)) { g_array[1] = 100; }
void g_boxes_write(void) _requires(_live(g_boxes)) _ensures(_live(g_boxes)) { g_boxes.a[1].n = 100; }

struct box g_structs[2];
void g_structs_write(void) _requires(_live(g_structs)) _ensures(_live(g_structs)) { g_structs[1].n = 100; }

struct _refine_value(uint32_t v, this.n == v && v < 5) valued { uint32_t n; };
struct valueds { struct valued a[2]; };
void valueds_write(struct valueds *p) { p->a[1].n = 100; }
struct _refine(_forall(size_t i, i < 2 ==> this.b[i] < 7)) quantified { uint32_t b[2]; };
struct quantifieds { struct quantified q[2]; };
void quantifieds_write(struct quantifieds *p) { p->q[1].b[0] = 60; }
void nullable_write(_nullable struct boxes *p) { if (p) p->a[0].n = 100; }
void array_write(_array struct boxes *p, size_t i) _requires(i < p._length) { p[i].a[1].n = 40; }
union either g_either;
void g_either_write(void) _requires(_live(g_either)) _ensures(_live(g_either)) {
  g_either.d = (struct box){100};
}
