#include "pal.h"
#include <stddef.h>

// #615: `ArrayFill` has only the fill/read helpers some module names, and
// the ones they call.

// `struct widget` does not check. `struct holder`'s module has its own
// `widget[2]` helpers, which are no use of `ArrayFill`'s.
struct widget {
  _refine((_Bool)_inline_pulse(widget_ok $(this))) int id;
};

struct holder {
  struct widget w[2];
};

void declare_widgets(void)
{
  struct widget ws[2];
}

void use(_array const char *s, size_t n) _requires(s._length == n);
void trace(_plain const char *msg);

// Calls only `char[3]`'s `_from`, so must not depend on `struct widget`.
void fill_local(void)
{
  char buf[] = "ok";
  use(buf, 3);
}

// Literals passed to a `_plain` parameter are never filled.
void trace_all(void)
{
  trace("a");
  trace("abc");
  trace("abcd");
  trace("abcde");
  trace("abcdef");
  trace("abcdefg");
}

// Helpers only hand-written code names, in each spelling that counts.
// `Hand` (in `helpers/`) is outside the translation, so it uses one named here.
_include_pulse(Named_by_hand,
module AF = ArrayFill
let read4 = array_int8_t_1_4_read
let fill5 = array_int8_t_1_5_fill
let read5 = ArrayFill.array_int8_t_1_5_read
let upto6 = array_int8_t_1_6_upto
let array_int8_t_1_7_read = ArrayFill.array_int8_t_1_7_read
let read8 = AF.array_int8_t_1_8_read
let hand = Hand.read4
)

// A name qualified by another module is no use of `ArrayFill`'s.
_include_pulse(Qualified,
let fill_holder = Struct_holder.array_struct_widget_4_2_fill
)
