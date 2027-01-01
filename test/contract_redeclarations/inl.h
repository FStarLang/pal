#include <stdint.h>

/* Inline definitions shared by three files, each redeclaring them after. */
inline void inl_x(_out uint32_t *p)
{
    *p = 8;
}

inline void inl_y(_out uint32_t *p)
{
    *p = 8;
}
