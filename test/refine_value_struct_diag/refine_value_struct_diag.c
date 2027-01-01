// A `_refine_value` that a contract holding the value cannot state is refused,
// not dropped (#704).

#include "pal.h"
#include <stdint.h>

struct _refine_value(uint32_t v, v == this.n && v < 5) decl { uint32_t n; };
typedef _refine_value(uint32_t v, v == this && v < 5) uint32_t small;
struct _refine_value(uint32_t v, (_slprop) _inline_pulse(
    uint32_t_pts_to $(this.q) 1.0R $(v))) owner { _plain uint32_t *q; };

struct flexible { uint32_t len; struct decl tail[]; };
struct buffer { _array struct decl *q; };
struct target { small *q; };
struct bits { _refine_value(uint32_t v, v == this && v < 5) uint32_t b : 8; };

void flexible_tail(struct flexible *p);
void owned_buffer(struct buffer *p);
void owned_target(struct target *p);
void scalar_array(_array small *a);
void owner_array(_array struct owner *a);
struct owner owner_return(void);

const struct decl constant = { 100 };
