#include "pal.h"
#include <stdint.h>

struct padded_bytes {
  uint64_t header;
  uint32_t count;
  uint8_t data[];
};

struct padded_words {
  uint8_t tag;
  uint64_t header;
  uint16_t count;
  uint16_t data[];
};
