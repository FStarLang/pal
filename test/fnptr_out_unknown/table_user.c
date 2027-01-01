// A table whose entry's type is declared in a header, called in another file.

#include "fnptr_out_unknown.h"

int32_t via_table(struct ops *o)
    _ensures(return == 0)
{
    int32_t s;
    o->init(&s);
    return s;
}

// Must fail: the table's entry ensures 0.
int32_t via_table_bad(struct ops *o)
    _ensures(return == 1)
{
    int32_t s;
    o->init(&s);
    return s;
}
