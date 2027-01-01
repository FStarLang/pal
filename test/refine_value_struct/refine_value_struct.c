// A `_refine_value` on a struct declaration or on a struct's field is part of
// the contract of every function holding such a value, as `_refine` is (#704).

#include "pal.h"
#include <stdint.h>

struct _refine_value(uint32_t v, v == this.n && v < 5) decl { uint32_t n; };
struct field { _refine_value(uint32_t v, v == this && v < 5) uint32_t n; };
typedef _refine_value(uint32_t v, v == this && v < 5) uint32_t small;
typedef struct decl decl_t;
struct tfield { small n; };
struct outer { struct decl in; uint32_t k; };
struct holder { struct field *q; };
struct bare { uint32_t n; };
typedef _refine_value(uint32_t v, v == this.n && v < 5) struct bare bare_t;

// Relied on: at entry, for each way of passing a value.
uint32_t by_value(struct decl b) _ensures(return < 5) { return b.n; }
// A parameter named like the clause's own variable.
uint32_t by_name(struct decl v) _ensures(return < 5) { return v.n; }
uint32_t by_pointer(struct decl *p) _ensures(return < 5) { return p->n; }
uint32_t by_const(const struct decl *p) _ensures(return < 5) { return p->n; }
uint32_t by_typedef(decl_t *p) _ensures(return < 5) { return p->n; }
uint32_t by_typedef_clause(bare_t *p) _ensures(return < 5) { return p->n; }
uint32_t by_nullable(_nullable struct decl *p) _ensures(return < 5)
{
    if (p == 0) return 0;
    return p->n;
}
uint32_t by_field(struct field *p) _ensures(return < 5) { return p->n; }
uint32_t by_field_value(struct field b) _ensures(return < 5) { return b.n; }
uint32_t by_typedef_field(struct tfield *p) _ensures(return < 5) { return p->n; }
uint32_t by_nested(struct outer *p) _ensures(return < 5) { return p->in.n; }
uint32_t by_nested_value(struct outer b) _ensures(return < 5) { return b.in.n; }
uint32_t by_scalar(small *p) _ensures(return < 5) { return *p; }
uint32_t by_owned(struct holder *p) _ensures(return < 5) { return p->q->n; }
uint32_t by_element(_array struct decl *a) _requires(a._length == 3) _ensures(return < 5)
{
    return a[1].n;
}
uint32_t by_field_element(_array struct field *a) _requires(a._length == 3)
    _ensures(return < 5)
{
    return a[1].n;
}

// Kept: at exit.
void set(struct decl *p, uint32_t x)
{
    if (x < 5) p->n = x;
}
void set_field(struct field *p) { p->n = 4; }
void set_nested(struct outer *p) { p->in.n = 4; p->k = 100; }
void set_element(_array struct decl *a) _requires(a._length == 3) { a[1].n = 4; }
void init(_out struct decl *p) { p->n = 1; }
struct decl make(void) { struct decl b; b.n = 1; return b; }
struct field make_field(void) { struct field b; b.n = 1; return b; }
void count(struct decl *p)
{
    uint32_t i = 0;
    while (i < 4)
        _invariant(_live(i) && _live(*p) && i <= 4 && p->n < 5)
    {
        p->n = i;
        i = i + 1;
    }
}

struct decl g;
uint32_t read_global(void) _requires(_live(g)) _ensures(_live(g) && return < 5)
{
    return g.n;
}
void write_global(void) _requires(_live(g)) _ensures(_live(g)) { g.n = 4; }

// Functions with no body.
void ext(struct decl *p);
void ext_out(_out struct decl *p);
void ext_value(struct decl b);
void ext_consumes(_consumes struct decl *p);
struct decl ext_make(void);
_pure uint32_t ext_pure(struct decl b) _ensures(return == b.n + 1);

uint32_t callers(void) _ensures(return < 5)
{
    struct decl b;
    ext_out(&b);
    set(&b, 9);
    ext(&b);
    ext_value(b);
    b.n = 100;
    b = ext_make();
    _assert(ext_pure(b) <= 5);
    return b.n;
}

// Ownership: the value read through the field is the one bound.
struct _refine_value(uint32_t v, (_slprop) _inline_pulse(
    uint32_t_pts_to $(this.q) 1.0R $(v) ** pure (UInt32.v $(v) < 5))) owner {
    _plain uint32_t *q;
};
struct owner_field {
    _refine_value(uint32_t v, (_slprop) _inline_pulse(uint32_t_pts_to $(this) 1.0R $(v)))
        _plain uint32_t *q;
};
struct owner_outer { struct owner in; };

uint32_t owner_read(struct owner *p) _ensures(return < 5) { return *p->q; }
uint32_t owner_read_value(struct owner b) _ensures(return < 5) { return *b.q; }
uint32_t owner_read_name(struct owner v) _ensures(return < 5) { return *v.q; }
void owner_write(struct owner *p) { *p->q = 3; }
void owner_field_write(struct owner_field *p) { *p->q = 100; }
void owner_nested(struct owner_outer *p) { *p->in.q = 3; }
void owner_ext(struct owner *p);
void owner_ext_value(struct owner b);
void owner_call(struct owner *p) { owner_ext(p); owner_write(p); }
void owner_call_value(struct owner b) { owner_ext_value(b); }
