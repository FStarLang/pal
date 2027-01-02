/* A body PAL refuses is translated as `admit()`, with the reason in an F*
 * comment. The reasons for the calls below name `*(*ss)->p` and `(*s)`,
 * where `(*` would open a comment inside that one: the directory would then
 * not parse, and the true functions beside them would fail too (#608). */

#include <stdint.h>
#include "pal.h"

struct S { int32_t *p; int32_t x; };
struct PAIR { int32_t a; int32_t b; };

int32_t peek_ss(const struct S *const *ss);
void touch_one(int32_t *p);

int32_t reach_refused(const struct S *s)
{
    return peek_ss(&s);
}

void interior_refused(struct PAIR *s)
{
    touch_one(&(*s).a);
}

int32_t twice(int32_t x)
    _requires(x > -1000 && x < 1000)
    _ensures(return == x + x)
{
    return x + x;
}

void set_b(struct PAIR *s)
    _ensures(s->b == 1 && s->a == _old(s->a))
{
    s->b = 1;
}
