#include "falcon.h"
char do_debug;
#if FALCON_FPR_MODE != 2
#error This comparison requires the fixed-point mode
#endif
#define SHOW __attribute__((visibility("default")))
SHOW size_t braga_size(unsigned l) {return FALCON_EXPANDEDKEY_SIZE(l);}
SHOW size_t braga_scratch(unsigned l) {return FALCON_TMPSIZE_EXPANDPRIV(l);}
SHOW int braga_expand(void *out,size_t size,const void *sk,size_t skn,void *tmp,size_t tn){
    return falcon_expand_privkey(out,size,sk,skn,tmp,tn);
}
SHOW int braga_public(void *pk,size_t pkn,const void *sk,size_t skn,void *tmp,size_t tn){
    return falcon_make_public(pk,pkn,sk,skn,tmp,tn);
}
