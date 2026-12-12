#include "prepare.h"

size_t falcon_expanded_key_size(unsigned logn)
{
    if (logn != 9 && logn != 10)
        return 0;
    return expanded_key_len(logn);
}
