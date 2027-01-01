#include "pal.h"
#include <stdint.h>

typedef union word {
    struct { int32_t lo; uint32_t hi; };
    uint64_t bits;
} word;

struct entry { uint32_t count; word saved; };
union _overlay view { struct entry entry; uint64_t prefix; };
struct group { uint32_t tag; struct entry entries[12]; };
struct one { uint32_t tag; struct entry entries[1]; };

/* #613: an initializer of fresh storage is stored one element at a time, and
   with twelve elements the step that finds them all written timed out. */
void fresh_group(_plain struct group *p)
  _requires(_inline_pulse(struct_group_pts_to_uninit $(p)))
  _ensures(_inline_pulse(exists* g. struct_group_pts_to $(p) 1.0R g))
{
    _ghost_stmt($unfold-uninit(struct group) $(p));
    *p = (struct group){ .tag = 1 };
}

/* What the elements hold is still known afterwards. */
void fresh_values(_plain struct group *p)
  _requires(_inline_pulse(struct_group_pts_to_uninit $(p)))
  _ensures(_inline_pulse(exists* g. struct_group_pts_to $(p) 1.0R g **
      pure (g.fld_tag == 9ul
            /\ (FStar.Seq.index g.fld_entries 5).fld_count == 6ul
            /\ (FStar.Seq.index g.fld_entries 11).fld_count == 12ul)))
{
    _ghost_stmt($unfold-uninit(struct group) $(p));
    *p = (struct group){ .tag = 9, .entries = { {0}, {0}, {0}, {0}, {0}, { .count = 6 },
                                                {0}, {0}, {0}, {0}, {0}, { .count = 12 } } };
}

/* A claim about the first element, which the chain of updates buries
   deepest, stays within reach. */
struct octet { uint32_t tag; struct entry entries[8]; };

void fresh_first(_plain struct octet *p)
  _requires(_inline_pulse(struct_octet_pts_to_uninit $(p)))
  _ensures(_inline_pulse(exists* g. struct_octet_pts_to $(p) 1.0R g **
      pure ((FStar.Seq.index g.fld_entries 0).fld_count == 3ul)))
{
    _ghost_stmt($unfold-uninit(struct octet) $(p));
    *p = (struct octet){ .tag = 9, .entries = { { .count = 3 } } };
}

/* Must fail: the element's count is 5. */
void fresh_one_bad(_plain struct one *p)
  _requires(_inline_pulse(struct_one_pts_to_uninit $(p)))
  _ensures(_inline_pulse(exists* g. struct_one_pts_to $(p) 1.0R g **
      pure ((FStar.Seq.index g.fld_entries 0).fld_count == 6ul)))
{
    _ghost_stmt($unfold-uninit(struct one) $(p));
    *p = (struct one){ .tag = 9, .entries = { { .count = 5 } } };
}
