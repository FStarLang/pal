#include "pal.h"
#include <stdint.h>

/* A `break` inside a loop that is itself inside a `switch` case exits the
 * loop, not the switch: the statements after the loop still run. */
int32_t after_loop(int32_t s)
    _ensures(s == 0 ==> return == 7)
{
    int32_t r = 0;
    switch (s) {
    case 0: {
        int32_t i = 0;
        while (i < 10)
            _invariant(i <= 3 && r == 0)
        {
            if (i == 3)
                break;
            i = i + 1;
        }
        r = 7;
        break;
    }
    default:
        r = 1;
        break;
    }
    return r;
}

int32_t after_for(int32_t s)
    _ensures(s == 2 ==> return == 9)
{
    int32_t r = 0;
    switch (s) {
    case 2:
        for (int32_t i = 0; i < 10; i++)
            _invariant(i <= 10 && r == 0)
        {
            break;
        }
        r = 9;
        break;
    default:
        break;
    }
    return r;
}
