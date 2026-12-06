#include "pal.h"
#include <stdint.h>

int32_t counter;

/* A contract that hands in a points-to of a global at a fraction has said how
   much of it the function holds: the function is not also granted the whole
   global, and the read goes through the global's fixed address. */
int32_t read_counter(void)
    _requires(_inline_pulse(int32_t_pts_to $(&counter) 0.5R $`v))
    _ensures(_inline_pulse(int32_t_pts_to $(&counter) 0.5R $`v ** pure ($(return) == $`v)))
{
    return counter;
}

/* The same, spelled with the global's address by name, and passed on to a
   callee that asks for the same fraction. */
int32_t read_twice(void)
    _requires(_inline_pulse(int32_t_pts_to Global_counter.addr_var_counter 0.5R $`v **
                            pure (Int32.v $`v < 1000 /\ Int32.v $`v > -1000)))
    _ensures(_inline_pulse(int32_t_pts_to Global_counter.addr_var_counter 0.5R $`v **
                           pure (Int32.v $(return) == Int32.v $`v + Int32.v $`v)))
{
    return read_counter() + counter;
}

/* Elsewhere the global is written, so it is mutable and a function that
   only says `_live` is granted the whole of it as before. */
void bump_counter(void)
    _requires(_live(counter))
    _requires(counter < 100)
    _ensures(_live(counter))
{
    counter = counter + 1;
}
