#include "../include/falcon_q64.h"
#include "params.h"
#include "prepare.h"

size_t falcon_expanded_key_size(unsigned logn)
{
    if (!falcon_logn_valid(logn))
        return 0;
    return expanded_key_len(logn);
}
