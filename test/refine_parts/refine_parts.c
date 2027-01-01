// A `_refine` on the elements of an array field, on a member of a union and on
// a mutable global is part of every contract that holds the value (#709).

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

void scalars_write(struct scalars *p, uint32_t i) _requires(i < 2) { p->a[i] = 3; }
void boxes_write(struct boxes *p) { p->a[1].n = 4; }
void ranges_write(struct ranges *p) { p->a[0].lo = 0; p->a[0].hi = 7; }
void outer_write(struct outer *p) { p->in.a[0].n = 4; }

uint32_t scalars_read(struct scalars *p, uint32_t i) _requires(i < 2) _ensures(return < 5) {
  return p->a[i];
}
uint32_t boxes_read(struct boxes *p) _ensures(return < 5) { return p->a[1].n; }
uint32_t ranges_read(struct ranges *p) _ensures(return >= p->a[1].lo) { return p->a[1].hi; }
uint32_t grid_read(struct grid *p) _ensures(return < 5) { return p->a[1][2].n; }
uint32_t nested_read(struct nested *p) _ensures(return < 5) { return p->b[1].a[0].n; }
uint32_t outer_read(struct outer *p) _ensures(return < 5) { return p->in.a[1].n; }
uint32_t boxes_value(struct boxes b) _ensures(return < 5) { return b.a[0].n; }

void boxes_call(struct boxes *p) {
  boxes_write(p);
  p->a[0].n = boxes_read(p);
}

struct tagged { union { struct box d; uint32_t z; } u; };
union either { struct box d; uint32_t z; };

void tagged_box(struct tagged *p) { p->u.d = (struct box){3}; }
void tagged_other(struct tagged *p) { p->u.z = 100; }
uint32_t tagged_read(struct tagged *p) _requires(p->u.d._active) _ensures(return < 5) {
  return p->u.d.n;
}
void either_box(union either *p) { p->d = (struct box){3}; }
uint32_t either_read(union either *p) _requires(p->d._active) _ensures(return < 5) {
  return p->d.n;
}

struct box g_box;
small g_small;
_refine(this < 5) uint32_t g_scalar;
struct range g_range;
small g_array[3];
struct boxes g_boxes;

void globals_write(void)
  _requires(_live(g_box) && _live(g_small) && _live(g_scalar))
  _ensures(_live(g_box) && _live(g_small) && _live(g_scalar))
{
  g_box.n = 4;
  g_small = 3;
  g_scalar = 2;
}
uint32_t g_box_read(void) _requires(_live(g_box)) _ensures(_live(g_box)) _ensures(return < 5) {
  return g_box.n;
}
uint32_t g_range_read(void)
  _requires(_live(g_range)) _ensures(_live(g_range)) _ensures(return >= g_range.lo)
{
  return g_range.hi;
}
void g_array_write(void) _requires(_live(g_array)) _ensures(_live(g_array)) { g_array[1] = 4; }
uint32_t g_array_read(void) _requires(_live(g_array)) _ensures(_live(g_array)) _ensures(return < 5) {
  return g_array[2];
}
uint32_t g_boxes_read(void) _requires(_live(g_boxes)) _ensures(_live(g_boxes)) _ensures(return < 5) {
  return g_boxes.a[1].n;
}

// A pointer in a union is not owned, so neither its length nor the right to
// free it is part of the contract.
typedef uint8_t *key _refine(this._length == 32) _array;
struct keyed { union { key k; _allocated key owned; uint64_t id; } u; };
void keyed_id(struct keyed *p) { p->u.id = 1; }

struct box g_structs[2];
void g_structs_write(void) _requires(_live(g_structs)) _ensures(_live(g_structs)) { g_structs[1].n = 4; }
uint32_t g_structs_read(void) _requires(_live(g_structs)) _ensures(_live(g_structs)) _ensures(return < 5) {
  return g_structs[0].n;
}
void grid_write(struct grid *p) { p->a[1][1].n = 4; }

// `_refine_value`, and a clause with a quantifier of its own.
struct _refine_value(uint32_t v, this.n == v && v < 5) valued { uint32_t n; };
struct valueds { struct valued a[2]; };
void valueds_write(struct valueds *p) { p->a[1].n = 4; }
uint32_t valueds_read(struct valueds *p) _ensures(return < 5) { return p->a[1].n; }

struct _refine(_forall(size_t i, i < 2 ==> this.b[i] < 7)) quantified { uint32_t b[2]; };
struct quantifieds { struct quantified q[2]; };
void quantifieds_write(struct quantifieds *p) { p->q[1].b[0] = 6; }

uint32_t nullable_read(_nullable struct boxes *p) _ensures(return < 5) {
  if (p) return p->a[0].n;
  return 0;
}
uint32_t array_read(_array struct boxes *p, size_t i)
  _requires(i < p._length) _ensures(return < 5)
{
  return p[i].a[1].n;
}
void array_write(_array struct boxes *p, size_t i) _requires(i < p._length) { p[i].a[1].n = 4; }
void fill(struct boxes *p) {
  for (size_t i = 0; i < 2; i++)
    _invariant(_live(i) && _live(*p) && i <= 2)
  {
    p->a[i].n = 3;
  }
}
struct boxes make(void) { struct boxes b = {{{1}, {2}}}; return b; }
uint32_t make_read(void) _ensures(return < 5) { struct boxes b = make(); return b.a[1].n; }

union arrays { struct box a[2]; uint32_t z; };
uint32_t arrays_read(union arrays *p) _requires(p->a._active) _ensures(return < 5) {
  return p->a[1].n;
}
union either g_either;
void g_either_other(void) _requires(_live(g_either)) _ensures(_live(g_either)) { g_either.z = 100; }

// The annotation may be on any declaration of the global.
extern _refine(this < 5) uint32_t g_first;
uint32_t g_first;
uint32_t g_first_read(void) _requires(_live(g_first)) _ensures(_live(g_first)) _ensures(return < 5) {
  return g_first;
}
_plain struct box g_plain;
void g_plain_write(void) _requires(_live(g_plain)) _ensures(_live(g_plain)) { g_plain.n = 100; }
