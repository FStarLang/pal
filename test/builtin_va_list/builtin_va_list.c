#include "pal.h"
#include <stdarg.h>
#include <stdint.h>

void consume(va_list args);

void forward(va_list args)
{
    consume(args);
}

uint32_t keep(uint32_t value)
    _ensures(return == value)
{
    return value;
}
