#include "pal.h"
#include <stdint.h>
#include <stdlib.h>

struct padded_bytes {
  uint64_t header;
  uint32_t count;
  _refines(this._length == count) uint8_t data[];
};

struct padded_words {
  uint8_t tag;
  uint64_t header;
  uint16_t count;
  uint16_t data[];
};

uint8_t padded_get(struct padded_bytes *v, uint32_t i)
    _preserves(i < v->count)
    _ensures(return == v->data[i])
{
    return v->data[i];
}

void padded_set(struct padded_bytes *v, uint32_t i, uint8_t x)
    _preserves(i < v->count)
    _ensures(v->data[i] == x)
    _ensures(v->header == 7)
{
    v->data[i] = x;
    v->header = 7;
}

_allocated _nullable typedef struct padded_bytes *padded_ptr;

padded_ptr padded_new(uint32_t n)
{
    struct padded_bytes *v = calloc(1, sizeof(struct padded_bytes) + n * sizeof(uint8_t));
    if (v == NULL) {
        return NULL;
    }
    v->count = n;
    v->header = 7;
    return v;
}

padded_ptr padded_new_filled(uint32_t n, uint8_t x)
{
    struct padded_bytes *v = malloc(sizeof(struct padded_bytes) + n * sizeof(uint8_t));
    if (v == NULL) {
        return NULL;
    }
    v->count = n;
    v->header = 7;
    for (uint32_t i = 0; i < n; i = i + 1)
        _invariant(_live(i))
        _invariant(_inline_pulse(
            exists* (s: FStar.Seq.seq (option UInt8.t)).
              (array_pts_to (maybe_repr uint8_t_repr (SizeT.v 1sz)) (SizeT.v 1sz)
                 (SizeT.v uint8_t_alignof)
                 ($(v) +! Struct_padded_bytes.struct_padded_bytes_offsetof_data) 1.0R s) **
              (pure (FStar.Seq.length s == UInt32.v $(n))) **
              (pure (forall (k: nat). k < FStar.Seq.length s ==> k < UInt32.v $(i)
                                      ==> Some? (FStar.Seq.index s k)))
        ))
    {
        v->data[i] = x;
    }
    return v;
}
