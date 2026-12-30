#include "pal.h"
#include <stdint.h>

/* The block's local is in the way of a name declared only later. */
int shadowed_annotation(void) {
    { int late_number = 7; }
    _ghost_stmt(assert (pure ($(late_number) == 1)));
    return 1;
}
static const int late_number = 1;
static const int private_number = 1;
int raw_private_reference(void) {
    _ghost_stmt(assert (pure (Global_private_number.var_private_number == 1)));
    return private_number + late_number;
}
int static_local(void) {
    static int value;
    return value;
}
typedef _plain int *annotated_pointer;
extern annotated_pointer annotation_object;
int __pal_tu_reserved;
int __pal_block_0_site_address;
_block_storage int *shadowed_extern(int value) {
    { extern int value; return &value; }
}
int link_renamed(void) __asm__("native_renamed");
int reserved_local(int __pal_tu_parameter) {
    int __pal_tu_local = __pal_tu_parameter;
    return __pal_tu_local;
}
typedef _plain int *redeclared_pointer;
typedef _nullable int *redeclared_pointer;
