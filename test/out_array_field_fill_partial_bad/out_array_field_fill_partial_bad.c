#include "pal.h"
#include <stdint.h>

/* The control for `out_array_field_fill`: the last element of the array
   field is never written, so the field never becomes values, the object is
   never gathered, and the `_out` parameter is not a value at the end. */

struct range {
	uint64_t Start;
	uint32_t Count;
	uint32_t Reserved[3];
};

void range_partial(_out struct range *o)
{
	o->Start = 1;
	o->Count = 2;
	o->Reserved[0] = 3;
	o->Reserved[1] = 4;
}
