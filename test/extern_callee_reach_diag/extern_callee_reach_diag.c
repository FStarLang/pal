/* A function with neither a body nor a contract gets a contract from its
 * parameter types, which owns what they point at. C lets it write more: what
 * a pointer it reaches points at, when that pointer is not one the contract
 * follows. A caller that knows what is there would keep believing it, so the
 * call is refused (#608). */

#include "reach.h"

struct L { struct L *next; int32_t v; };
struct CR { _core_ref int32_t *back; int32_t n; };
struct U { union { int32_t *p; int64_t l; } u; int32_t n; };
struct AR { int32_t *ps[2]; int32_t n; };
struct PS { struct S *s; int32_t n; };
struct OW { _owning _nullable struct S *s; int32_t n; };
struct AS { _array struct S *a; int32_t n; };
struct PL { _plain int32_t *q; int32_t n; };
struct NF2 { int32_t *p; _nullable int32_t *maybe; };
struct EM { struct NF2 in; int32_t k; };
struct node { struct node *const *pp; int32_t v; };
typedef int32_t *IP;

void touch_pp(int32_t **pp);             /* e.g. { **pp = 0; } */
void touch_cpp(int32_t *const *pp);
void touch_td(const IP *p);
void touch_ppp(int32_t ***p);             /* e.g. { ***p = 0; } */
void touch_l(struct L *l);                /* e.g. { l->next->v = 0; } */
void touch_cr(struct CR *c);
void touch_u(struct U *u);
void touch_ar(struct AR *a);
void touch_ps(const struct PS *o);        /* e.g. { *o->s->p = 0; } */
void touch_ow(struct OW *o);
void touch_as(struct AS *o);
void touch_pl(struct PL *o);
void touch_em(const struct EM *e);
void touch_val(struct NF s);
void touch_arr(_array struct S *a);      /* e.g. { *a[0].p = 0; } */
void touch_node(const struct node *n);
int32_t get_pp(int32_t **pp);

/* The issue's `int **` and `int *const *`. */
int32_t pp(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    touch_pp(&p);
    return x;
}

int32_t cpp(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    touch_cpp(&p);
    return x;
}

/* `const` on a pointer typedef is on the pointer: `int32_t *const *`. */
void td(const IP *p)
{
    touch_td(p);
}

void ppp(int32_t ***p)
{
    touch_ppp(p);
}

/* The issue's `_nullable` field. */
int32_t nf(void)
{
    int32_t x = 1;
    struct NF s;
    s.maybe = &x;
    s.n = 0;
    touch_nf(&s);
    return x;
}

/* Pointers a struct does not own: a self-referential one, `_core_ref`, a
   union member, array elements, and `_plain` with no ownership stated. */
int32_t list(void)
{
    struct L b;
    b.next = 0;
    b.v = 1;
    struct L a;
    a.next = &b;
    a.v = 0;
    touch_l(&a);
    return b.v;
}

void core_ref(struct CR *c)
{
    touch_cr(c);
}

void union_member(struct U *u)
{
    touch_u(u);
}

void array_field(struct AR *a)
{
    touch_ar(a);
}

void plain_field(struct PL *o)
{
    touch_pl(o);
}

/* What a pointed-to struct owns, the struct's own `_pts_to` aside: through a
   pointer, an `_owning _nullable` one, and an `_array` of them, as a field or
   a parameter. */
void pointed_struct(const struct PS *o)
{
    touch_ps(o);
}

void owning_struct(struct OW *o)
{
    touch_ow(o);
}

void array_of_structs(struct AS *o)
{
    touch_as(o);
}

void array_param(_array struct S *a)
{
    touch_arr(a);
}

/* An embedded struct's field, and a struct passed by value. */
void embedded(const struct EM *e)
{
    touch_em(e);
}

void by_value(struct NF s)
{
    touch_val(s);
}

/* Behind a pointer to `const`, `**n->pp` is a `struct node`, whose `pp`
   reaches a writable one. */
void self_chain(struct node *n)
{
    touch_node(n);
}

/* Through a function pointer, and in a condition. */
int32_t via_pointer(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    void (*f)(int32_t **) = touch_pp;
    f(&p);
    return x;
}

int32_t in_condition(int32_t c)
{
    int32_t x = 1;
    int32_t *p = &x;
    if (c > 0 && get_pp(&p) > 0)
        return 0;
    return x;
}

/* Pointers the contract owns nothing behind, though what they reach may be
   written: `_core_ref`, `_plain` (also a value) and `_arrayptr` parameters,
   and `_out` storage that already holds a pointer. */
void touch_core(_core_ref int32_t *p);
void touch_plain(_plain int32_t *p);
void touch_arrayptr(_arrayptr int32_t *p);
void touch_plain_value(_plain struct S s);
void touch_out(_out int32_t **pp);        /* e.g. { **pp = 0; *pp = 0; } */
void touch_out_struct(_out struct S *o);  /* e.g. { *o->p = 0; o->p = 0; } */

int32_t core_param(void)
{
    int32_t x = 1;
    touch_core(&x);
    return x;
}

int32_t plain_param(void)
{
    int32_t x = 1;
    touch_plain(&x);
    return x;
}

int32_t arrayptr_param(void)
{
    int32_t x = 1;
    touch_arrayptr(&x);
    return x;
}

void plain_value(struct S s)
{
    touch_plain_value(s);
}

int32_t out_written(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    touch_out(&p);
    return x;
}

int32_t out_struct_written(void)
{
    int32_t x = 1;
    struct S s;
    s.p = &x;
    s.n = 0;
    touch_out_struct(&s);
    return x;
}

/* A flexible array member of pointers, and of structs with one, and a
   `_plain` field when the refinement states another field's ownership. */
struct FA { uint32_t count; _refines(this._length == count) int32_t *ps[]; };
struct FS { uint32_t count; _refines(this._length == count) struct S es[]; };
struct _refine_value(int32_t v, (_slprop) _inline_pulse(
    int32_t_pts_to $(this.p) 1.0R $(v))) TWO {
    _plain int32_t *p;
    _plain int32_t *q;
};
void touch_fa(struct FA *f);
void touch_fs(struct FS *f);
void touch_two(struct TWO *t);

void flex_pointers(struct FA *f)
{
    touch_fa(f);
}

void flex_structs(struct FS *f)
{
    touch_fs(f);
}

void partly_by_hand(struct TWO *t)
{
    touch_two(t);
}

/* The rest of an array or struct around the object handed over: another
   element, by address, by decay, of a heap block, or before the start of an
   `_array`, and the rest of a struct from its first member, also through a
   local pointer. */
struct P2 { int32_t a; int32_t b; };
void touch_one(int32_t *p);               /* e.g. { p[1] = 0; } */
void touch_from(_array int32_t *a);       /* e.g. { a[-1] = 0; } */

int32_t element(void)
{
    int32_t arr[4] = {1, 1, 1, 1};
    touch_one(&arr[0]);
    return arr[1];
}

int32_t decayed(void)
{
    int32_t arr[4] = {1, 1, 1, 1};
    touch_one(arr);
    return arr[1];
}

int32_t heap_block(void)
{
    int32_t *b = malloc(4 * sizeof(int32_t));
    if (b == 0)
        return 0;
    b[0] = 1;
    b[1] = 1;
    touch_one(b + 1);
    int32_t r = b[0];
    free(b);
    return r;
}

int32_t array_from(void)
{
    int32_t arr[4] = {1, 1, 1, 1};
    touch_from(&arr[1]);
    return arr[0];
}

int32_t first_member(void)
{
    struct P2 s;
    s.a = 1;
    s.b = 1;
    touch_one(&s.a);
    return s.b;
}

int32_t through_local(void)
{
    struct P2 s;
    s.a = 1;
    s.b = 1;
    int32_t *q = &s.a;
    touch_one(q);
    return s.b;
}

/* The refinement of a pointer typedef owns what it points at, but not what
   the pointer stored there points at. */
typedef _plain int32_t **owned_pp _refine((_slprop) _inline_pulse(
    exists* v. int32_t_ptr_pts_to $(this) 1.0R v));
void touch_owned_pp(owned_pp p);

int32_t stated_pointee(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    touch_owned_pp(&p);
    return x;
}

/* `_out` storage a pointer may be in: whether it is written before the call,
   or on one path only, it is not known to hold none. */
int32_t out_unwritten(void)
{
    int32_t *p;
    touch_out(&p);
    return 0;
}

int32_t out_one_path(int32_t c)
{
    int32_t x = 1;
    int32_t *p;
    if (c != 0)
        p = &x;
    touch_out(&p);
    return x;
}

/* The first member of a first member, the only member of an element of an
   array of structs, a one-element array as a first member, and the first
   member of a larger union. */
struct IN1 { int32_t a; };
struct OUT1 { struct IN1 in; int32_t b; };
struct W1 { int32_t a[1]; int32_t b; };
union U1 { int32_t a; int64_t l; };

int32_t nested_first(void)
{
    struct OUT1 o;
    o.in.a = 1;
    o.b = 1;
    touch_one(&o.in.a);
    return o.b;
}

int32_t element_member(void)
{
    struct IN1 arr[2] = {{1}, {1}};
    touch_one(&arr[0].a);
    return arr[1].a;
}

int32_t one_element_first(void)
{
    struct W1 w = {{1}, 1};
    touch_one(&w.a[0]);
    return w.b;
}

int32_t union_first(void)
{
    union U1 u;
    u.l = 1;
    touch_one(&u.a);
    return 0;
}

/* Through a function pointer whose specification is `touch_one`'s. */
int32_t via_spec(void (*f)(int32_t *) _refine((_slprop) _inline_pulse(
                     is_valid $(this) true (pre_of Funcptr_touch_one.func_touch_one__fp)
                         (post_of Funcptr_touch_one.func_touch_one__fp))))
{
    int32_t arr[2] = {1, 1};
    f(&arr[0]);
    return arr[1];
}

void pass_touch_one(void)
{
    via_spec(touch_one);
}

/* `_out` storage through a function pointer whose target is known. */
int32_t out_via_pointer(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    void (*f)(_out int32_t **) = touch_out;
    f(&p);
    return x;
}

/* A specification given through a typedef, and `_out` storage through a
   function pointer whose specification is that of a function with no
   contract. */
typedef void (*touch_one_fn)(int32_t *) _refine((_slprop) _inline_pulse(
    is_valid $(this) true (pre_of Funcptr_touch_one.func_touch_one__fp)
        (post_of Funcptr_touch_one.func_touch_one__fp)));

int32_t via_typedef(touch_one_fn f)
{
    int32_t arr[2] = {1, 1};
    f(&arr[0]);
    return arr[1];
}

int32_t via_out_spec(void (*f)(_out int32_t **) _refine((_slprop) _inline_pulse(
                         is_valid $(this) true (pre_of Funcptr_touch_out.func_touch_out__fp)
                             (post_of Funcptr_touch_out.func_touch_out__fp))))
{
    int32_t x = 1;
    int32_t *p = &x;
    f(&p);
    return x;
}

void pass_specs(void)
{
    via_typedef(touch_one);
    via_out_spec(touch_out);
}

/* A body that hands its parameter on, directly or through another such
   body, is checked as a call to the function it hands it to. (`hand_twice`
   comes first, so that finding it takes a second round.) */
void hand_twice(int32_t *r);
void hand(int32_t *q);

void hand_twice(int32_t *r)
{
    hand(r);
}

void hand(int32_t *q)
{
    touch_one(q);
}

int32_t handed(void)
{
    int32_t arr[2] = {1, 1};
    hand(&arr[0]);
    return arr[1];
}

int32_t handed_twice(void)
{
    int32_t arr[2] = {1, 1};
    hand_twice(&arr[0]);
    return arr[1];
}

/* A function under a C library name, but not with its type, is not the C
   library's. */
#include "shadow.h"

int32_t shadowed(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    strlen(&p);
    return x;
}

/* So is a body that hands it on through a call through a function pointer,
   whose specification names the function or which is assigned it, or
   through a field of a local struct. */
void hand_through(int32_t *q, touch_one_fn f)
{
    f(q);
}

void hand_assigned(int32_t *q)
{
    void (*g)(int32_t *) = touch_one;
    g(q);
}

struct HOLD { int32_t *p; int32_t n; };

void hand_stored(int32_t *q)
{
    struct HOLD h;
    h.p = q;
    h.n = 0;
    touch_one(h.p);
}

int32_t handed_through(void)
{
    int32_t arr[2] = {1, 1};
    hand_through(&arr[0], touch_one);
    return arr[1];
}

int32_t handed_assigned(void)
{
    int32_t arr[2] = {1, 1};
    hand_assigned(&arr[0]);
    return arr[1];
}

int32_t handed_stored(void)
{
    int32_t arr[2] = {1, 1};
    hand_stored(&arr[0]);
    return arr[1];
}

/* Whatever else a body does with the pointer it is given but read through
   it or compare it counts as handing it on: a copy in a local, a function
   pointer copied from another local, or held in a field of a local struct,
   and a store into a local through a pointer to it. */
struct CALL { void (*cb)(int32_t *); int32_t n; };

void hand_local(int32_t *q)
{
    int32_t *s = q;
    touch_one(s);
}

void hand_copied(int32_t *q)
{
    void (*g2)(int32_t *) = touch_one;
    void (*g)(int32_t *) = g2;
    g(q);
}

void hand_field_fp(int32_t *q)
{
    struct CALL c;
    c.cb = touch_one;
    c.n = 0;
    c.cb(q);
}

void hand_through_local(int32_t *q)
{
    struct HOLD h;
    struct HOLD *ph = &h;
    ph->p = q;
    ph->n = 0;
    touch_one(h.p);
}

void hand_cell(int32_t *q)
{
    int32_t *cell = 0;
    int32_t **pc = &cell;
    *pc = q;
    touch_one(cell);
}

int32_t handed_local(void)
{
    int32_t arr[2] = {1, 1};
    hand_local(&arr[0]);
    return arr[1];
}

int32_t handed_copied(void)
{
    int32_t arr[2] = {1, 1};
    hand_copied(&arr[0]);
    return arr[1];
}

int32_t handed_field_fp(void)
{
    int32_t arr[2] = {1, 1};
    hand_field_fp(&arr[0]);
    return arr[1];
}

int32_t handed_through_local(void)
{
    int32_t arr[2] = {1, 1};
    hand_through_local(&arr[0]);
    return arr[1];
}

int32_t handed_cell(void)
{
    int32_t arr[2] = {1, 1};
    hand_cell(&arr[0]);
    return arr[1];
}

/* A pointer derived from the parameter: what a call returned for it, on its
   own or as a member of a struct the call returned, its address as `&*q`,
   and `q + 1`. */
int32_t *same(int32_t *q)
{
    return q;
}

void hand_returned(int32_t *q)
{
    touch_one(same(q));
}

struct HOLD hold(int32_t *q)
{
    return (struct HOLD){q, 0};
}

void hand_member(int32_t *q)
{
    touch_one(hold(q).p);
}

void hand_address(int32_t *q)
{
    touch_one(&*q);
}

void hand_offset(int32_t *q)
{
    touch_one(q + 1);
}

int32_t handed_returned(void)
{
    int32_t arr[2] = {1, 1};
    hand_returned(&arr[0]);
    return arr[1];
}

int32_t handed_member(void)
{
    int32_t arr[2] = {1, 1};
    hand_member(&arr[0]);
    return arr[1];
}

int32_t handed_address(void)
{
    int32_t arr[2] = {1, 1};
    hand_address(&arr[0]);
    return arr[1];
}

int32_t handed_offset(void)
{
    int32_t arr[2] = {1, 1};
    hand_offset(&arr[0]);
    return arr[1];
}
