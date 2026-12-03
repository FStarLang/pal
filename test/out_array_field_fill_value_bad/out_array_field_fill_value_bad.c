#include "pal.h"
#include <stdint.h>

/* The control for `out_array_field_fill`: the elements are all written, but
   not with what the contract claims, and the gathered value says so. */

struct range {
	uint64_t Start;
	uint32_t Count;
	uint32_t Reserved[3];
};

void range_swapped(_out struct range *o, uint32_t a, uint32_t b)
_requires(a != b)
_ensures(o->Reserved[0] == a)
{
	o->Start = 1;
	o->Count = 2;
	o->Reserved[0] = b;
	o->Reserved[1] = a;
	o->Reserved[2] = a;
}
