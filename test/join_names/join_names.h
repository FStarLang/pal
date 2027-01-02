#ifndef JOIN_NAMES_H
#define JOIN_NAMES_H
#include <stdint.h>

typedef int32_t i32;
#define IS_FREE(v) ((v) == 0)

struct S { int32_t r; int32_t pad; };
struct P { struct S s; uint8_t tag; };

_refine(this.len <= this.cap)
typedef struct { uint32_t len; uint32_t cap; } buf;

#endif
