#include "pal.h"
#include <stdint.h>

/* The control for `out_array_field_fill`: an element of the array field is
   read before anything writes it. Through the `maybe` view the element is
   only storage, so the read has no value to return and F* rejects it. */

struct range {
	uint64_t Start;
	uint32_t Count;
	uint32_t Reserved[3];
};

uint32_t range_read_unwritten(_out struct range *o)
{
	o->Reserved[0] = 3;
	uint32_t x = o->Reserved[1];
	o->Reserved[1] = 4;
	o->Reserved[2] = 5;
	o->Start = 1;
	o->Count = 2;
	return x;
}
