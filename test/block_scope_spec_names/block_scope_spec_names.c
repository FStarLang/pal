#include "pal.h"
#include <stddef.h>
#include <stdint.h>

/* A specification names the declarations visible where it stands: those of
   the enclosing blocks, from the declaration on, hide the file-scope ones.
   `block_scope_spec_names_bad` makes the false claims. */

struct S { int32_t a; };
union U { uint8_t b; };
typedef uint64_t T;

/* Before the inner declaration and after its block, the outer one is meant. */
void tag(void) {
  _assert(sizeof(struct S) == 4);
  struct S { int32_t a; int32_t b; int32_t c; };
  _assert(sizeof(struct S) == 12);
  size_t n = sizeof(struct S);
  _assert(n == sizeof(struct S));
  { struct S { uint8_t a; }; _assert(sizeof(struct S) == 1); }
  { union U { uint8_t b[20]; }; _assert(sizeof(union U) == 20); }
  { _assert(sizeof(union U) == 1); }
  _assert(sizeof(struct S) == 12);
}
void unshadowed(void) {
  struct S2 { int32_t a; int32_t b; };
  typedef uint32_t T2;
  _assert(sizeof(struct S2) == 8 && sizeof(T2) == 4);
}
/* A function's own contract is at file scope. */
void td(uint64_t x) _requires(x == 4294967296) _ensures(sizeof(T) == 8) {
  _assert((T)x == x);
  typedef uint32_t T;
  _assert((T)x == 0);
  _assert(_forall(T i, i <= 0xffffffff));
  _assert(sizeof(T) == 4);
}
void loops(uint32_t n) _ensures(sizeof(T) == 8) {
  typedef uint8_t T;
  uint32_t i = 0;
  while (i < n) _invariant(_live(i)) _invariant(sizeof(T) == 1) {
    typedef uint16_t T;
    i = i + 1;
    _assert(sizeof(T) == 2);
  }
  if (n > 3) _ensures(sizeof(T) == 1) { typedef uint16_t T; _assert(sizeof(T) == 2); } else { _assert(sizeof(T) == 1); }
}
uint32_t gotos(uint32_t n) _ensures(return == 0) {
  typedef uint8_t T;
  if (n > 3) goto out;
  n = 1;
out: _ensures(sizeof(T) == 1)
  return 0;
}
/* A variable hides a typedef too, so this is a subtraction. */
uint32_t obj(void) {
  uint8_t T = 1;
  _assert((T) - 1 == 0);
  return 0;
}
void lit(void) {
  struct S { int32_t a; int32_t b; };
  struct S x = { .a = 1, .b = 2 };
  _assert((((struct S){ .a = 1, .b = 2 }).b == x.b));
  typedef struct S T;
  _assert((((T){ .a = 1, .b = 2 }).b == x.b));
}
void ghost(void) {
  typedef uint8_t T;
  uint8_t v = 3;
  _ghost_stmt(let z : $type(T) = 3uy; let zq : (y:UInt8.t{y == 3uy}) = z);
}
/* A record declared in another one's fields belongs to the block. */
void nested(void) {
  struct S { struct In { int32_t a; int32_t b; } i; };
  _assert(sizeof(struct In) == 8 && sizeof(struct S) == 8);
}
void nested2(void) {
  struct S { struct In { int32_t a; } i; };
  _assert(sizeof(struct In) == 4);
}
void expr(void) {
  size_t n = sizeof(struct S { int64_t q; int64_t r; });
  _assert(n == 16 && sizeof(struct S) == 16);
}
void sz(void) {
  typedef uint8_t size_t;
  _assert(sizeof(size_t) == 1);
}
#define BLOCK(ty, k) { typedef ty T; _assert(sizeof(T) == k); }
void mac(void) { BLOCK(uint8_t, 1) BLOCK(uint16_t, 2) _assert(sizeof(T) == 8); }
/* A prototype in a block sees the block's names. */
void proto(void) {
  typedef uint8_t T;
  void other(uint32_t q) _requires(sizeof(T) == 1);
  other(1);
}
void ref(void) {
  typedef uint16_t T;
  uint32_t y _refine(sizeof(T) == 2) = 4;
  y = 5;
}
void td_struct(void) {
  typedef struct { uint8_t a; uint8_t b; } T;
  _assert(sizeof(T) == 2);
  T x = { 1, 2 };
  _assert(x.a == 1);
}

/* Back at file scope, nothing of the functions above is left. */
_let(_Bool wide(uint32_t x), sizeof(T) == 8 && sizeof(struct S) == 4)
void file_scope(uint32_t x) { _assert(wide(x)); }
