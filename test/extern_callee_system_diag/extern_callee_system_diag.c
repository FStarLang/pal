/* Only the C standard library's functions are taken to do what C specifies
 * of them (C11 7.1.4). One of the program's own, with neither a body nor a
 * contract, is checked as any other is even when clang counts its header a
 * system one, and a library function still may write around an object whose
 * address it is given, directly or through a body that hands it on (#608). */

#include <string.h>
#include <vendor.h>
#include "marked.h"
#include "pal.h"

int32_t isystem_pp(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    vendor_pp(&p);
    return x;
}

int32_t isystem_elem(void)
{
    int32_t arr[2] = {1, 1};
    vendor_elem(&arr[0]);
    return arr[1];
}

int32_t pragma_pp(void)
{
    int32_t x = 1;
    int32_t *p = &x;
    marked_pp(&p);
    return x;
}

/* `strncpy` writes `n` characters (C11 7.24.2.4). */
int32_t library_elem(const char *src)
{
    char buf[2] = {'a', 'a'};
    strncpy(&buf[0], src, 2);
    return buf[1] == 'a';
}

int32_t library_decayed(const char *src)
{
    char buf[2] = {'a', 'a'};
    strncpy(buf, src, 2);
    return buf[1] == 'a';
}

/* A body that hands its parameter on to `strncpy`. */
void copy2(char *dst, const char *src)
{
    strncpy(dst, src, 2);
}

int32_t library_handed(const char *src)
{
    char buf[2] = {'a', 'a'};
    copy2(&buf[0], src);
    return buf[1] == 'a';
}
