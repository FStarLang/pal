/* #639: an anonymous member's type is named after its member path, so
   `version`, before `range`, does not rename `range`'s type. */
#include "pal.h"
#include <stddef.h>
#include <stdint.h>

struct S {
    uint32_t kind;
    struct { uint8_t major; uint8_t minor; } version;
    struct { uint32_t lo; uint32_t hi; } range;
    struct { struct { uint16_t x; } inner; } outer;
    struct { uint32_t y; } inner;
};

/* Two anonymous types that `P_anon_a_anon_b` would name, one packed: the
   second gets a name, and a layout, of its own. */
struct P {
    struct { uint8_t c; uint32_t v; } __attribute__((packed)) a_anon_b;
    struct { struct { uint8_t c; uint32_t v; } b; } a;
};

/* Intentionally false: listed in expected-verification-failures.txt. */
size_t packed_size_false(struct P *p) _ensures(return == 8)
{
    return sizeof(p->a_anon_b);
}

/* `cb`'s two anonymous types get names of their own, and not the declared
   `F_anon_cb_2`. */
struct F_anon_cb_2 { uint8_t c; uint32_t v; } __attribute__((packed));

struct F {
    void (*cb)(struct { uint8_t c; } *p, struct { uint8_t c; uint32_t v; } *q);
};

/* Intentionally false: listed in expected-verification-failures.txt. */
size_t tag_size_false(void) _ensures(return == 8)
{
    return sizeof(struct F_anon_cb_2);
}

_include_pulse(S_spec,
  let ordered (r: Struct_S_anon_range.struct_S_anon_range) : prop =
    UInt32.v r.Struct_S_anon_range.fld_lo <= UInt32.v r.Struct_S_anon_range.fld_hi
)

void set_range(struct S *s)
    _ensures(_inline_pulse(pure (S_spec.ordered $(s->range))))
{
    s->range.lo = 1;
    s->range.hi = 2;
}
