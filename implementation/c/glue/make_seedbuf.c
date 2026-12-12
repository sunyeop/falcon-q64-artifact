/* make_seedbuf, extracted unchanged from sign.c of Pornin's c-fn-dsa-fx32.64
 * at revision 10e9c031 (the rest of that file is not used). */

#include "sign_inner.h"

/* see sign_inner.h */
NOINLINE
int
make_seedbuf(uint8_t *seedbuf, const uint8_t *sign_key,
	const uint8_t *mu, const void *seed, size_t seed_len,
	const void *impl_id)
{
	shake_context sc;

	/* For hedging support, we need the hash of the private key. */
	if (sign_key != NULL) {
		unsigned logn = sign_key[0] & 0x0F;
		unsigned nbits = fg_nbits(logn);
		shake_init(&sc, 256);
		shake_inject(&sc, sign_key + 1, nbits << (logn - 2));
		shake_flip(&sc);
		shake_extract(&sc, seedbuf, SEEDBUF_LEN);
	}

	/* The derived seed is obtained as:
	     SHAKE256(impl_id || SHAKE256(f||g)[40] || mu || seed)[40]
	   We already have SHAKE256(f||g)[40] in seedbuf[].

	   WARNING:
	   --------

	   'impl_id' is an identifier that characterizes the
	   implementation variant: if two implementations do not perform
	   _exactly_ the same floating-point operations in the same
	   order, then they may diverge at some point, even if working
	   on the same private key and same seed. If somebody indeed
	   uses the same private key, same message and same seed in two
	   such implementations, then the divergence may reveal
	   sensitive information on the private key. We want to avoid
	   that, which is why there is an additional 'impl_id'. For the
	   "official" code, impl_id is the empty string; here, we use an
	   arbitrary 8-byte value. If another implementation may futher
	   diverge, then it MUST change the impl_id value here.

	   (Here I am using the implementation date as identifier; the
	   8-byte size is meant to preserve alignment of inputs in SHAKE.) */
	shake_init(&sc, 256);
	if (impl_id != NULL) {
		shake_inject(&sc, impl_id, 8);
	}
	shake_inject(&sc, seedbuf, SEEDBUF_LEN);
	shake_inject(&sc, mu, 64);

	/* We need some entropy. If none was provided, then we use the
	   system RNG. */
	if (seed == NULL) {
		if (!sysrng(seedbuf, SEEDBUF_LEN)) {
			return 0;
		}
		seed = seedbuf;
		seed_len = SEEDBUF_LEN;
	}
	shake_inject(&sc, seed, seed_len);
	shake_flip(&sc);
	shake_extract(&sc, seedbuf, SEEDBUF_LEN);
	return 1;
}

