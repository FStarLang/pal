/* A header of the program's own that marks itself a system header and
   declares a function under a name of the C library's, with another type. */
#pragma GCC system_header
#include <stdint.h>

void strlen(int32_t **pp);               /* e.g. { **pp = 0; } */
