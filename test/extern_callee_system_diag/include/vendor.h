/* A library of the program's own, found through `-isystem include`
   (compile_flags.txt), so a system header to clang. */
#include <stdint.h>

void vendor_pp(int32_t **pp);          /* e.g. { **pp = 0; } */
void vendor_elem(int32_t *p);          /* e.g. { p[1] = 0; } */
