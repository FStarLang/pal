#include "pal.h"
#include <stdint.h>
#include "callees.h"

/* #617: the join of an `if` or a `switch` with an `_ensures` keeps the value
   of state that no arm writes -- a parameter's pointee, with what its owned
   pointers reach, and at a `switch` a local -- also when the function makes
   a call outside the arms or has a ghost step, and through a loop inside an
   arm. After an arm that makes a call, every pointee is bound afresh: the
   call may write what it does not own. */

#define TOUCH() touch()

struct P { int32_t a; int32_t b; };
typedef struct P *PP;
struct H { int32_t *q; int32_t n; };

int32_t g;

void setg(void)
    _requires(_live(g))
    _ensures(_live(g) && g == 9)
{
    g = 9;
}

_include_pulse(JoinGhostHelpers,
  fn set_g_helper ()
    requires exists* v. int32_t_pts_to Global_g.addr_var_g 1.0R v
    ensures int32_t_pts_to Global_g.addr_var_g 1.0R 9l
  {
    int32_t_write Global_g.addr_var_g 9l
  }

  let my_setg = Func_setg.func_setg
)

static int32_t twice(int32_t x)
    _requires(x >= 0 && x < 1000)
    _ensures(return == 2 * x)
{
    return x + x;
}

/* A call after the join, before it, in its condition or in the `switch`'s
   scrutinee. A global no case writes is kept as well. */
int32_t if_call_after(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    touch();
    return r;
}

int32_t switch_call_after(int32_t x)
    _ensures(return == 7)
{
    int32_t k = 7;
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    touch();
    return k;
}

int32_t if_call_before_field(PP p, int32_t x)
    _requires(p->a == 0)
    _ensures(p->a == 0 && return >= 0)
{
    TOUCH();
    int32_t r = 0;
    if (x > 0 && x < 100)
        _ensures(r >= 0)
    {
        r = (x > 5) ? x : 1;
    }
    return r;
}

int32_t if_call_in_cond(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (id(x) > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_call_scrutinee(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 && return == 7)
{
    int32_t k = 7;
    int32_t r = 0;
    switch (id(x))
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t switch_global_call_after(int32_t x)
    _requires(_live(g) && g == 4)
    _ensures(_live(g) && g == 4)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    touch();
    return r;
}

/* Joins nested in an arm, in a block of its own. */
int32_t if_nested_switch_call_after(int32_t *p, int32_t x, int32_t y)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        {
            int32_t t = 1;
            switch (y)
                _ensures(_live(r) && r >= 0)
            {
            case 1: r = t; break;
            default: r = 2; break;
            }
        }
    }
    touch();
    return r;
}

/* The pointee written by the call in the condition is pinned after it. */
int32_t if_cond_writes(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 9)
{
    int32_t r = 0;
    if (set9_ret(p) > x)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

/* Must fail: the call in the condition wrote `*p`. */
int32_t if_cond_writes_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (set9_ret(p) > x)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

/* A `static` callee, a second parameter another call writes after the join,
   and an array parameter. */
int32_t if_static_call_after(int32_t *p, int32_t *q, int32_t x)
    _requires(*p == 0 && x >= 0 && x < 100)
    _ensures(*p == 0 && *q == 9 && return >= 0)
{
    int32_t r = 0;
    if (x > 10)
        _ensures(r >= 0 && r < 100)
    {
        r = x;
    }
    set9(q);
    return twice(r);
}

int32_t if_array_call_after(_array int32_t *a, int32_t x)
    _requires(a._length == 2 && a[0] == 0)
    _ensures(a[0] == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    touch();
    return r;
}

/* The join inside a loop body, with a call after it in the body. */
int32_t if_call_in_loop(int32_t *p, int32_t n)
    _requires(*p == 0 && n >= 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    for (int32_t i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && r >= 0 && *p == 0)
    {
        if (i > 2)
            _ensures(r >= 0)
        {
            r = 1;
        }
        touch();
    }
    return r;
}

/* An arm that returns, or leaves by `goto`, and a call after the join. */
int32_t if_return_call_after(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r == 1)
    {
        if (x > 100) {
            return 0;
        }
        r = 1;
    }
    else
    {
        r = 1;
    }
    touch();
    return r;
}

int32_t if_goto_call_after(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
        if (x == 1) {
            goto out;
        }
    }
    touch();
out:
    return r;
}

/* A loop inside an arm keeps what the join keeps: neither its invariant nor
   the join's clause has to restate a pointee the loop does not reach. */
int32_t if_loop_arm_call(int32_t *p, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            r = i;
        }
    }
    touch();
    return r;
}

int32_t if_loop_arm_nocall(int32_t *p, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(*p == 0 && return >= 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            r = i;
        }
    }
    return r;
}

int32_t switch_loop_case_call(int32_t *p, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    switch (n)
        _ensures(_live(r) && r >= 0)
    {
    case 1:
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            r = i;
        }
        break;
    default: r = 2; break;
    }
    touch();
    return r;
}

int32_t arr_loop_arm_call(_array int32_t *a, int32_t n, int32_t x)
    _requires(a._length == n && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0 && r <= i)
        {
            if (a[i] > 0) { r = r + 1; }
        }
    }
    touch();
    return r;
}

int32_t if_then_loop_arm_call(int32_t *p, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        int32_t s = 0;
        if (n > 5) { s = 1; }
        while (s < 1) _invariant(s >= 0 && s <= 1 && r >= 0) { s = s + 1; }
        r = s;
    }
    touch();
    return r;
}

/* Must fail: the loop writes `*p`. */
int32_t if_loop_arm_write_bad(int32_t *p, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            *p = i;
            r = i;
        }
    }
    touch();
    return r;
}

/* The code after a label an arm jumps to is translated in that arm, but is
   not part of it: it keeps only what is kept where the label is. */
int32_t gt_loop(int32_t *p, int32_t x, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
        if (x == 1) { goto out; }
    }
    r = 2;
out:
    for (int32_t i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && r >= 0)
    {
        *p = i;
    }
    return r;
}

int32_t gt_if2(int32_t *p, int32_t x, int32_t y)
    _requires(*p == 0)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
        if (x == 1) { goto out; }
    }
    r = 2;
out:
    if (y > 5)
        _ensures(r >= 0)
    {
        *p = 3;
    }
    return r;
}

/* Still refused, as on main: after the label, an arm or a loop body calls
   `touch`, and a join, like a loop's invariant, forgets every pointee when
   its body makes a call, even to a callee that is handed nothing; the claim
   itself holds. */
int32_t gt_arm_touch_forgets(int32_t *p, int32_t x, int32_t y)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
        if (x == 1) { goto out; }
    }
    return r;
out:
    if (y > 0)
        _ensures(r >= 0)
    {
        touch();
        r = 3;
    }
    return r;
}

int32_t gt_loop_touch_forgets(int32_t *p, int32_t x, int32_t n)
    _requires(*p == 0 && n >= 0 && n < 100)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
        if (x == 1) { goto out; }
    }
    return r;
out:
    for (int32_t i = 0; i < n; i++)
        _invariant(i >= 0 && i <= n && r >= 0)
    {
        touch();
    }
    return r;
}

/* A call through a function pointer after the join. */
int32_t if_indirect_after(int32_t *p, int32_t x)
    _requires(*p == 0 && x > -100 && x < 100)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    int32_t (*op)(int32_t) = neg;
    int32_t y = op(x);
    return r + (y - y);
}

/* After an arm that makes a call, what the clause restates is all that is
   known of a pointee. */
int32_t if_arm_call_restated(int32_t *p, int32_t *q, int32_t x)
    _requires(*p == 0 && *q == 0)
    _ensures(*p == 0 && (*q == 0 || *q == 9))
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && *p == 0 && (*q == 0 || *q == 9))
    {
        set9(q);
        r = 1;
    }
    return r;
}

int32_t switch_arm_call_restated(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 || *p == 9)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0 && (*p == 0 || *p == 9))
    {
    case 1: set9(p); r = 1; break;
    default: r = 2; break;
    }
    return r;
}

int32_t if_arm_indirect_restated(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 || *p == 9)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (*p == 0 || *p == 9))
    {
        void (*w)(int32_t *) = put9;
        w(p);
        r = 1;
    }
    return r;
}

/* Still refused, as on main: a join forgets every pointee when an arm makes a
   call, even to a callee that is handed nothing, like `touch`; the claim
   itself holds. */
int32_t if_arm_touch_forgets(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        touch();
        r = 1;
    }
    return r;
}

/* Must fail: an arm calls something that may write `*p` -- a callee handed
   `p` or a copy of it, also in an operand of `||`, or one whose contract does
   not say what it leaves -- and `*p == 0` is not restated. */
int32_t if_arm_call_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = set9_ret(p);
    }
    return r;
}

int32_t if_arm_or_call_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if ((int64_t)x > 0)
        _ensures((r >= 0))
    {
        r = (x > 1 || set9_ret(p) > 0) ? 1 : 0;
    }
    return r;
}

int32_t if_arm_alias_call_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    iptr q = p;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        set9(q);
        r = 1;
    }
    touch();
    return r;
}

int32_t switch_arm_call_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: set9(p); r = 1; break;
    default: r = 2; break;
    }
    return r;
}

int32_t if_arm_external_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        wr(p);
        r = 1;
    }
    return r;
}

/* A read-only ghost step (`assert`) writes nothing: before the join, in an
   arm, or in an expression. */
int32_t if_ghost(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    _ghost_stmt(assert pure (True));
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost(int32_t x)
    _ensures(return == 7)
{
    int32_t k = 7;
    int32_t r = 0;
    _ghost_stmt(assert pure (True));
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t if_ghost_in_arm(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        _ghost_stmt(assert pure (Int32.v $(x) > 0));
        r = 1;
    }
    return r;
}

/* Also when it reads the value of `*p`, a field or a local. */
int32_t if_ghost_reads(struct P *p, int32_t x)
    _requires(p->a == 0 && p->b == 1)
    _ensures(p->a == 0 && p->b == 1)
{
    int32_t r = 0;
    _ghost_stmt(assert pure (Int32.v $(p->a) == 0 /\ Int32.v $(*p).fld_b == 1));
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_reads(int32_t x)
    _ensures(return == 7)
{
    int32_t k = 7;
    int32_t r = 0;
    _ghost_stmt(assert pure (Int32.v $(k) == 7));
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

/* The other read-only forms: `with ... . assert ...` and `let x = e` of
   one antiquotation. */
int32_t if_ghost_with_read(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0)
{
    _ghost_stmt(with (v: Int32.t). assert (int32_t_pts_to $(p) 1.0R v));
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_let(int32_t x)
    _ensures(return == 7)
{
    int32_t k = 7;
    _ghost_stmt(let k0 = $(k));
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

/* An `assert` is read-only whatever it names. */
int32_t if_ghost_names_alias(struct P *o, int32_t *p, int32_t x)
    _requires(*p == 0 && o->a == 1)
    _ensures(*p == 0 && o->a == 1)
{
    int32_t *pa = &o->a;
    _ghost_stmt(assert pure (let _ = $(pa) in True));
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_expr(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 0 && return == 7)
{
    int32_t k = 7;
    int32_t r = (_ghost_stmt(assert pure (True)), 0);
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

/* Must fail: a ghost step that is not one of the read-only forms writes,
   in the model only, what C leaves alone -- `*p` through a copy of `p`, a
   local by its address, `*p` through the argument of the call a
   `pal_at_call` hint runs at, a local through a pointer to it or through one
   a struct holds, `*p` through one a struct holds, either by its generated
   name or through a `with` binder, or a global by running a function's
   model, an `_include_pulse` helper, or a `let`-bound alias of the model. */
int32_t if_ghost_alias_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    iptr q = p;
    _ghost_stmt(int32_t_write $(q) 1l);
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_local_write_bad(int32_t x)
    _ensures(return == 9)
{
    int32_t k = 7;
    _ghost_stmt(int32_t_write $&(k) 9l);
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t if_at_call_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    _ghost_stmt(pal_at_call int32_t_write $arg(0) 1l);
    int32_t r = plain0(p);
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_alias_write_bad(int32_t x)
    _ensures(return == 9)
{
    int32_t k = 7;
    int32_t *q = &k;
    _ghost_stmt(int32_t_write $(q) 9l);
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t switch_ghost_field_write_bad(int32_t x)
    _ensures(return == 9)
{
    int32_t k = 7;
    struct H h;
    h.q = &k;
    h.n = 0;
    _ghost_stmt(int32_t_write $(h.q) 9l);
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t if_ghost_field_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    struct H h;
    h.q = p;
    h.n = 0;
    _ghost_stmt(int32_t_write $(h.q) 1l);
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_locname_bad(int32_t x)
    _ensures(return == 9)
{
    int32_t k = 7;
    _ghost_stmt(int32_t_write loc_k 9l);
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t switch_ghost_fn_global_bad(int32_t x)
    _requires(_live(g) && g == 0)
    _ensures(_live(g) && g == 9)
{
    _ghost_stmt(func_setg ());
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return r;
}

int32_t if_ghost_with_write_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    _ghost_stmt(with (q: ptr) (v: Int32.t). assert (int32_t_pts_to q 1.0R v); int32_t_write q 1l);
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_ghost_with_write_bad(int32_t x)
    _ensures(return == 9)
{
    int32_t k = 7;
    _ghost_stmt(with (q: ptr) (v: Int32.t). assert (int32_t_pts_to q 1.0R v); int32_t_write q 9l);
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return k;
}

int32_t switch_ghost_helper_bad(int32_t x)
    _requires(_live(g) && g == 0)
    _ensures(_live(g) && g == 9)
{
    _ghost_stmt(JoinGhostHelpers.set_g_helper ());
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return r;
}

int32_t switch_ghost_fn_alias_bad(int32_t x)
    _requires(_live(g) && g == 0)
    _ensures(_live(g) && g == 9)
{
    _ghost_stmt(JoinGhostHelpers.my_setg ());
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return r;
}

/* The statements of a ghost step are split as F* reads it: a comment with a
   brace in it, or primed names, must not hide the `;` before a write. */
int32_t wl_comment_brace_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    _ghost_stmt(assert emp (* { *); int32_t_write $(p) 1l);
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t wp_prime_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    _ghost_stmt(assert (pure (forall (a': nat). True)); int32_t_write var_p 1l; assert (pure (forall (b': nat). True)));
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t if_ghost_varname_bad(int32_t *p, int32_t x)
    _requires(*p == 0)
    _ensures(*p == 1)
{
    _ghost_stmt(int32_t_write var_p 1l);
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

/* A pointee with owned pointers, which no arm writes: its fields and what
   they reach keep their values, also when an arm reads them or the function
   calls. */
int32_t if_deep(struct N *p, int32_t x)
    _requires(p->v == 0)
    _ensures(p->v == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

int32_t switch_deep_call_after(struct N *p, int32_t x)
    _requires(p->v == 0 && *p->q == 3)
    _ensures(p->v == 0 && *p->q == 3)
{
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    touch();
    return r;
}

int32_t if_deep_reads(struct N *p, int32_t x)
    _requires(p->v == 0 && *p->q == 3)
    _ensures(p->v == 0 && *p->q == 3 && return >= 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = *p->q + p->v;
    }
    return r;
}

int32_t if_deep_loop(struct N *p, int32_t n)
    _requires(p->v == 0 && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            r = i;
        }
    }
    return r;
}

int32_t if_deep_loop_kept(struct N *p, int32_t n)
    _requires(p->v == 0 && *p->q == 3 && n >= 0 && n < 100)
    _ensures(p->v == 0 && *p->q == 3 && return >= 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            r = i;
        }
    }
    return r;
}

int32_t if_deep_loop_read(struct N *p, int32_t n)
    _requires(p->v == 0 && n >= 0 && n < 100)
    _ensures(return >= 0)
{
    int32_t r = 0;
    if (n > 0)
        _ensures(r >= 0)
    {
        for (int32_t i = 0; i < n; i++)
            _invariant(i >= 0 && i <= n && r >= 0)
        {
            r = i + p->v * 0;
        }
    }
    return r;
}

/* What the pointee holds when the join is reached is what is kept. */
int32_t if_deep_write_before(struct N *p, int32_t x)
    _requires(p->v == 0 && *p->q == 3)
    _ensures(p->v == 2 && *p->q == 4)
{
    *p->q = 4;
    p->v = 2;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    return r;
}

/* After an arm that writes through the pointee, the clause says what it
   holds. */
int32_t if_deep_restated(struct N *p, int32_t x)
    _requires(p->v == 0 && *p->q == 3)
    _ensures(p->v == 0 && (*p->q == 3 || *p->q == 5))
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && p->v == 0 && (*p->q == 3 || *p->q == 5))
    {
        *p->q = 5;
        r = 1;
    }
    return r;
}

/* Must fail: an arm writes what the owned pointer reaches, or a field. */
int32_t if_deep_write_bad(struct N *p, int32_t x)
    _requires(p->v == 0 && *p->q == 3)
    _ensures(*p->q == 3)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        *p->q = 5;
        r = 1;
    }
    return r;
}

int32_t if_deep_field_bad(struct N *p, int32_t x)
    _requires(p->v == 0)
    _ensures(p->v == 0)
{
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        p->v = 1;
        r = 1;
    }
    return r;
}

/* An `_out` parameter's pointee written before the join, which no arm
   writes, keeps its value too. */
int32_t if_out_before(_out int32_t *o, int32_t *p, int32_t x)
    _requires(*p == 4)
    _ensures(*o == 3 && *p == 4)
{
    *o = 3;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        r = 1;
    }
    touch();
    return r;
}

int32_t switch_out_before(_out int32_t *o, int32_t x)
    _ensures(*o == 3)
{
    *o = 3;
    int32_t r = 0;
    switch (x)
        _ensures(_live(r) && r >= 0)
    {
    case 1: r = 1; break;
    default: r = 2; break;
    }
    return r;
}

/* A struct `_out` whose field an arm writes, through an alias or directly,
   is what the clause says it is. */
int32_t if_out_struct_alias(_out struct P *o, int32_t x)
    _ensures(o->a == 1 || o->a == 5)
{
    o->a = 1;
    o->b = 2;
    int32_t *pa = &o->a;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (o->a == 1 || o->a == 5))
    {
        *pa = 5;
        r = 1;
    }
    touch();
    return r;
}

int32_t if_out_struct_field(_out struct P *o, int32_t x)
    _ensures(o->a == 1 || o->a == 5)
{
    o->a = 1;
    o->b = 2;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0 && (o->a == 1 || o->a == 5))
    {
        o->a = 5;
        r = 1;
    }
    touch();
    return r;
}

/* Must fail: an arm writes the `_out` pointee. */
int32_t if_out_arm_bad(_out int32_t *o, int32_t x)
    _ensures(*o == 3)
{
    *o = 3;
    int32_t r = 0;
    if (x > 0)
        _ensures(r >= 0)
    {
        *o = 4;
        r = 1;
    }
    return r;
}
