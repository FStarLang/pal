#ifndef C2PULSE
#include <stdint.h>

int32_t pure_sizes(int32_t n);
int32_t unevaluated_operand(int32_t n);
int32_t parameter_of_type(int32_t n);
int32_t parameter(int32_t n, int32_t a[n]);
int32_t local_array(int32_t n);
int32_t nested_sizes(int32_t n);

int main(void) {
    int32_t a[5] = { 0 };
    if (pure_sizes(5) != 5)
        return 1;
    if (unevaluated_operand(5) != 5)
        return 2;
    if (parameter_of_type(5) != 5)
        return 3;
    if (parameter(5, a) != 5)
        return 4;
    if (nested_sizes(5) != 5)
        return 5;
    return local_array(5) != 6;
}
#endif
