// Each function breaks a `_refine_value` on a struct declaration or on a
// struct's field, which its contract, or its callee's, states (#704).

#include "pal.h"
#include <stdint.h>

struct _refine_value(uint32_t v, v == this.n && v < 5) decl { uint32_t n; };
struct field { _refine_value(uint32_t v, v == this && v < 5) uint32_t n; };
typedef _refine_value(uint32_t v, v == this && v < 5) uint32_t small;
struct tfield { small n; };
struct outer { struct decl in; uint32_t k; };
struct bare { uint32_t n; };
typedef _refine_value(uint32_t v, v == this.n && v < 5) struct bare bare_t;

// At exit.
void pointer_bad(struct decl *p) { p->n = 100; }
void field_bad(struct field *p) { p->n = 100; }
void typedef_field_bad(struct tfield *p) { p->n = 100; }
void typedef_bad(bare_t *p) { p->n = 100; }
void nested_bad(struct outer *p) { p->in.n = 100; }
void scalar_bad(small *p) { *p = 100; }
void nullable_bad(_nullable struct decl *p) { if (p) p->n = 100; }
void element_bad(_array struct decl *a) _requires(a._length == 3) { a[1].n = 100; }
void out_bad(_out struct decl *p) { p->n = 100; }
struct decl return_bad(void) { struct decl b; b.n = 100; return b; }
struct field return_field_bad(void) { struct field b; b.n = 100; return b; }

struct decl g;
void global_bad(void) _requires(_live(g)) _ensures(_live(g)) { g.n = 100; }

// At a call.
void ext(struct decl *p);
void ext_const(const struct decl *p);
void ext_value(struct decl b);
void ext_field_value(struct field b);
void ext_nested_value(struct outer b);

void call_bad(void) { struct decl b; b.n = 100; ext(&b); }
void call_const_bad(void) { struct decl b; b.n = 100; ext_const(&b); }
void call_value_bad(void) { struct decl b; b.n = 100; ext_value(b); }
void call_field_value_bad(void) { struct field b; b.n = 100; ext_field_value(b); }
void call_nested_value_bad(void)
{
    struct outer b;
    b.in.n = 100;
    b.k = 1;
    ext_nested_value(b);
}

// `_plain` leaves the clause out, so it may not be relied on.
uint32_t plain_bad(_plain struct decl b) _ensures(return < 5) { return b.n; }

// Ownership.
struct _refine_value(uint32_t v, (_slprop) _inline_pulse(
    uint32_t_pts_to $(this.q) 1.0R $(v) ** pure (UInt32.v $(v) < 5))) owner {
    _plain uint32_t *q;
};
void owner_ext(struct owner *p);

void owner_bad(struct owner *p) { *p->q = 100; }
void owner_value_bad(struct owner b) { *b.q = 100; }
void owner_call_bad(_plain uint32_t *q)
{
    struct owner b;
    b.q = q;
    owner_ext(&b);
}
