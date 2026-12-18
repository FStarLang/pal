/* Structs whose layout depends on the pointer width, translated with
 * `--portable`: `Pulse.Lib.C.Palow.Target.ptr_64` is then abstract, and the
 * generated struct modules -- their sizes, offsets and the claim, reveal and
 * conceal proofs -- have to hold for 4-byte and 8-byte pointers alike. */
#include "pal.h"
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

/* A pointer and a size_t. */
typedef struct {
  const uint8_t *p;
  size_t n;
} span_t;

_requires(s != NULL) _ensures(return == s->n)
size_t span_len(const span_t *s) { return s->n; }

/* Every kind of field, with padding that moves with the width. */
struct mixed {
  uint8_t tag;
  void *ptr;
  uint64_t big;
  size_t len;
  uint16_t small;
  uint32_t mid;
  uint8_t last;
};

_ensures(return == 7)
uint64_t mixed_local(void)
{
  struct mixed m;
  m.tag = 1;
  m.ptr = NULL;
  m.big = 7;
  m.len = 3;
  m.small = 2;
  m.mid = 5;
  m.last = 9;
  return m.big;
}

_requires(m != NULL) _ensures(return == m->len)
size_t mixed_len(struct mixed *m)
{
  m->tag = 4;
  return m->len;
}

/* A struct inside a struct, after a pointer. */
struct outer {
  uint8_t *base;
  span_t inner;
  uint32_t flags;
};

_requires(o != NULL) _ensures(return == o->inner.n)
size_t outer_inner_len(const struct outer *o) { return o->inner.n; }

_ensures(return == 5)
size_t outer_local(void)
{
  struct outer o;
  o.base = NULL;
  o.inner.p = NULL;
  o.inner.n = 5;
  o.flags = 0;
  return o.inner.n;
}

/* A nested struct after a 32-bit field: 4 bytes of padding between them on a
   64-bit target, none on a 32-bit one. */
struct holder {
  uint32_t tag;
  span_t s;
};

_requires(h != NULL) _ensures(return == h->s.n)
size_t holder_len(const struct holder *h) { return h->s.n; }

/* An array of them. */
_requires(all._length == 4 && i < 4)
_ensures(all._length == 4)
_ensures(return == all[i].n)
size_t span_at(_array const span_t *all, size_t i)
{
  return all[i].n;
}

/* A constant table of them. */
struct entry {
  const char *name;
  size_t width;
  uint8_t kind;
};

static const struct entry table[3] = {
  { .name = NULL, .width = 1, .kind = 0 },
  { .name = NULL, .width = 2, .kind = 1 },
  { .name = NULL, .width = 4, .kind = 2 },
};

_requires(i < 3)
_ensures(return == table[i].width)
size_t entry_width(size_t i) { return table[i].width; }

/* sizeof, alignof and offsetof of a layout that moves. */
_ensures(return == sizeof(span_t))
size_t span_size(void) { return sizeof(span_t); }

_ensures(return == _Alignof(struct mixed))
size_t mixed_align(void) { return _Alignof(struct mixed); }

_ensures(return >= 2 * sizeof(void *))
size_t outer_size(void) { return sizeof(struct outer); }

/* A heap object whose size moves: a size_t and a byte, so 16 bytes or 8. */
struct counter {
  size_t count;
  uint8_t flag;
};

_allocated _nullable typedef struct counter *counter_optr;

counter_optr counter_new(void)
  _ensures(return->count == 0)
{
  struct counter *c = malloc(sizeof(*c));
  if (c == NULL) {
    return NULL;
  }
  *c = (struct counter){ .count = 0, .flag = 1 };
  return c;
}

/* A pointer followed by a field that is 8-aligned on every target: padding
 * after the pointer on 32-bit targets, none on 64-bit ones. And the other way
 * round: padding at the end on 32-bit targets only. */
struct ptr_then_u64 {
  const uint8_t *p;
  uint64_t v;
};

struct u64_then_ptr {
  uint64_t v;
  const uint8_t *p;
};

_requires(a != NULL && b != NULL)
_ensures(return == a->v + b->v)
uint64_t sum_v(const struct ptr_then_u64 *a, const struct u64_then_ptr *b)
  _requires(a->v < 1000 && b->v < 1000)
{
  return a->v + b->v;
}

_ensures(return == 3)
uint64_t padded_locals(void)
{
  struct ptr_then_u64 a;
  struct u64_then_ptr b;
  a.p = NULL;
  a.v = 1;
  b.v = 2;
  b.p = NULL;
  return a.v + b.v;
}

/* An array of width-dependent structs as a member: the array helpers carry
   the element size in their names (16 bytes or 8). */
struct batch {
  uint32_t count;
  span_t items[4];
};

_requires(b != NULL) _ensures(return == b->items[2].n)
size_t batch_third_len(const struct batch *b) { return b->items[2].n; }

/* A flexible array member after padding that only a 32-bit target has. */
struct blob {
  const uint8_t *p;
  uint64_t v;
  uint8_t data[];
};

_requires(b != NULL) _ensures(return == b->v)
uint64_t blob_value(const struct blob *b) { return b->v; }

/* A function pointer is a pointer: 4 bytes or 8. */
struct callback {
  uint8_t tag;
  int (*fn)(int);
  uint64_t ctx;
};

_requires(c != NULL) _ensures(return == c->ctx)
uint64_t callback_ctx(const struct callback *c) { return c->ctx; }

/* A flexible array member that starts inside the struct's tail padding: on a
   64-bit target only, and on a 32-bit target only. */
struct tail_on_wide {
  uint8_t tag;
  size_t n;
  uint32_t count;
  _refines(this._length == count) uint8_t data[];
};

struct tail_on_narrow {
  uint8_t tag;
  size_t n;
  uint64_t v;
  void *count_at;
  uint8_t data[];
};

void tail_on_wide_set(struct tail_on_wide *t, uint32_t i, uint8_t x)
  _preserves(i < t->count)
  _ensures(t->data[i] == x && t->n == 7)
{
  t->data[i] = x;
  t->n = 7;
}

_allocated _nullable typedef struct tail_on_wide *tail_on_wide_ptr;

_requires(n < 1000)
tail_on_wide_ptr tail_on_wide_new(uint32_t n)
{
  struct tail_on_wide *t = calloc(1, sizeof(struct tail_on_wide) + n * sizeof(uint8_t));
  if (t == NULL) return NULL;
  t->tag = 0;
  t->n = 7;
  t->count = n;
  return t;
}

_requires(t != NULL) _ensures(return == t->v)
uint64_t tail_on_narrow_v(const struct tail_on_narrow *t) { return t->v; }

/* A union with a member that is smaller than it on one width only, alone and
   as a member after padding. */
typedef union payload {
  int32_t number;
  int32_t *pointer;
} payload_t;

int32_t payload_number(payload_t *u)
  _preserves(u->number._active)
  _ensures(return == u->number)
{
  return u->number;
}

void payload_set(payload_t *u)
  _ensures(u->pointer._active)
{
  u->pointer = NULL;
}

struct tagged_payload {
  uint8_t tag;
  payload_t payload;
  size_t n;
};

_requires(t != NULL) _ensures(return == t->n)
size_t tagged_payload_n(const struct tagged_payload *t) { return t->n; }

/* A result that may be NULL: the check names what the callee's contract gives,
   its size included. */
struct pair {
  size_t a;
  uint32_t b;
};

_allocated _nullable typedef struct pair *pair_ptr;

pair_ptr pair_new(void)
{
  struct pair *m = malloc(sizeof(struct pair));
  if (m == NULL) return NULL;
  m->a = 3;
  m->b = 4;
  return m;
}

int pair_is_made(void)
{
  pair_ptr m = pair_new();
  if (m == NULL) return 0;
  free(m);
  return 1;
}

/* An array that may be NULL, of elements whose size depends on the width:
   read, written, and handed on to another function, also next to a guard that
   a call gave. */
_requires(all == NULL || all._length >= 1)
size_t first_or_zero(_nullable _array const span_t *all)
{
  size_t r = 0;
  if (all != NULL) r = all[0].n;
  return r;
}

_requires(all == NULL || all._length >= 1)
void clear_first(_nullable _array struct pair *all)
{
  if (all != NULL) all[0].a = 0;
}

_requires(all == NULL || all._length >= 1)
size_t first_after_call(_nullable _array const span_t *all)
{
  size_t r = first_or_zero(all);
  pair_ptr m = pair_new();
  if (m == NULL) return r;
  if (all != NULL) r = all[0].n;
  free(m);
  return r;
}

/* Padding right before a flexible array member, on a 64-bit target only. In the
   second one a 32-bit target has tail padding there instead. */
struct gap_before_tail {
  uint32_t count;
  _refines(this._length == count) size_t data[];
};

struct gap_or_tail_padding {
  uint8_t tag;
  uint64_t v;
  uint32_t count;
  _refines(this._length == count) size_t data[];
};

_allocated _nullable typedef struct gap_before_tail *gap_before_tail_ptr;
_allocated _nullable typedef struct gap_or_tail_padding *gap_or_tail_padding_ptr;

_requires(n < 1000)
gap_before_tail_ptr gap_before_tail_new(uint32_t n)
{
  struct gap_before_tail *t = calloc(1, sizeof(struct gap_before_tail) + n * sizeof(size_t));
  if (t == NULL) return NULL;
  t->count = n;
  return t;
}

_requires(n < 1000)
gap_or_tail_padding_ptr gap_or_tail_padding_new(uint32_t n)
{
  struct gap_or_tail_padding *t =
      calloc(1, sizeof(struct gap_or_tail_padding) + n * sizeof(size_t));
  if (t == NULL) return NULL;
  t->tag = 0;
  t->v = 7;
  t->count = n;
  return t;
}

void gap_or_tail_padding_set(struct gap_or_tail_padding *t, uint32_t i, size_t x)
  _preserves(i < t->count)
  _ensures(t->data[i] == x && t->v == 7)
{
  t->data[i] = x;
  t->v = 7;
}

/* An overlay union, whose members' sizes differ by width. */
union _overlay word {
  struct pair pair;
  uint32_t low;
  size_t size;
};

_requires(w->low._active)
uint32_t word_low(union word *w) { return w->low; }

_ensures(w->size == n)
void word_set(union word *w, size_t n) { w->size = n; }

_ensures(return == 3)
size_t word_set_pair(union word *w)
{
  w->pair.a = 3;
  w->pair.b = 4;
  return w->pair.a;
}
