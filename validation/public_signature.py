"""Check padded signatures through an independent implementation of the paper's byte and ring conventions.

Run on Linux: python3 public_signature.py PATH_TO_LIBFALCON_Q64_SO PATH_TO_KEYS
The C library only expands keys and signs. All signature checks below use the Python standard library.
"""
import argparse
import ctypes as c
from hashlib import shake_256
from pathlib import Path

Q = 12289

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def transform(values, root):
    if len(values) == 1:
        return values
    even = transform(values[::2], root * root % Q)
    odd = transform(values[1::2], root * root % Q)
    low, high = [], []
    w = 1
    for left, right in zip(even, odd):
        low.append((left + w * right) % Q)
        high.append((left - w * right) % Q)
        w = w * root % Q
    return low + high


def multiply_public(values, public):
    n = len(values)
    logn = n.bit_length() - 1
    psi = pow(7, 1024 // n, Q)
    omega = psi * psi % Q
    slots = transform([v * pow(psi, i, Q) % Q for i, v in enumerate(values)], omega)
    packed = int.from_bytes(public[1:], "little")
    for i in range(n):
        slot = int(format(i, f"0{logn}b")[::-1], 2)
        slots[slot] = slots[slot] * ((packed >> (14 * i)) & 0x3fff) % Q
    coeffs = transform(slots, pow(omega, -1, Q))
    return [v * pow(n, -1, Q) * pow(psi, -i, Q) % Q for i, v in enumerate(coeffs)]


def verify(sk, pk, ctx, msg, entropy, sig):
    logn = pk[0]
    n = 1 << logn
    assert len(sig) == {512: 666, 1024: 1280}[n] and sig[0] == 48 + logn
    mu = shake_256(shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)
    fg_len = 2 * n * {512: 6, 1024: 5}[n] // 8
    sk_seed = shake_256(sk[1:1 + fg_len]).digest(40)
    w = shake_256(b"FNDSAZAC" + sk_seed + mu + entropy).digest(40)
    salt = shake_256(w + bytes(1)).digest(40)
    assert sig[1:41] == salt
    byte_count = 2 * n
    while True:
        stream = shake_256(salt + mu).digest(byte_count)
        words = [int.from_bytes(stream[i:i + 2], "little") for i in range(0, byte_count, 2)]
        target = [w % Q for w in words if w < 5 * Q][:n]
        if len(target) == n:
            break
        byte_count *= 2
    encoded = int.from_bytes(sig[41:], "little")
    offset = 0
    sent = []
    for _ in range(n):
        low = (encoded >> offset) & 255
        magnitude = low >> 1
        offset += 8
        while offset < (len(sig) - 41) * 8 and not ((encoded >> offset) & 1):
            magnitude += 128
            offset += 1
        assert offset < (len(sig) - 41) * 8 and (magnitude or not (low & 1))
        offset += 1
        sent.append(-magnitude if low & 1 else magnitude)
    assert encoded >> offset == 0
    product = multiply_public(sent, pk)
    other = [(x - y + Q // 2) % Q - Q // 2 for x, y in zip(target, product)]
    assert max(map(abs, sent + other)) <= 840
    assert sum(x * x for x in sent + other) <= {512: 34034726, 1024: 70265242}[n]


def run(lib, keys):
    ptr, size = c.c_void_p, c.c_size_t
    lib.falcon_prepare_q64.argtypes = [ptr, size, ptr, size]
    lib.falcon_prepare_q64.restype = c.c_int
    lib.falcon_signing_key_new.argtypes = [ptr, size]
    lib.falcon_signing_key_new.restype = ptr
    lib.falcon_signing_key_free.argtypes = [ptr]
    lib.falcon_signing_key_free.restype = None
    lib.falcon_sign.argtypes = [ptr, ptr, size, ptr, size, ptr, ptr, size]
    lib.falcon_sign.restype = size
    verified = 0
    for logn in (9, 10):
        n = 1 << logn
        folder = keys / f"case_{n}_00"
        sk = (folder / f"key_{n}.bin").read_bytes()
        pk = (folder / f"public_{n}.bin").read_bytes()
        length = 105 + 14 * n + 8 * (n + (logn - 1) * n // 4)
        out = c.create_string_buffer(length)
        if lib.falcon_prepare_q64(sk, len(sk), out, length) != 1:
            raise RuntimeError(f"Expansion failed for {folder.name}")
        key = lib.falcon_signing_key_new(out, length)
        assert key
        try:
            for j, (clen, mlen) in enumerate([(0, 0), (1, 135), (70, 136), (135, 137), (255, 273)]):
                ctx = bytes((k + j) % 256 for k in range(clen))
                msg = bytes((k * 3 + j) % 256 for k in range(mlen))
                entropy = bytes((k + 9 * j) % 256 for k in range(40))
                expected = {512: 666, 1024: 1280}[n]
                sig = c.create_string_buffer(b"~" * (expected + 8), expected + 8)
                if lib.falcon_sign(key, ctx, clen, msg, mlen, entropy, sig, len(sig)) != expected:
                    raise RuntimeError(f"Signing failed for {folder.name}, test {j}")
                assert sig.raw[expected:] == b"~" * 8
                verify(sk, pk, ctx, msg, entropy, sig.raw[:expected])
                verified += 1
        finally:
            lib.falcon_signing_key_free(key)
    print(f"{verified} signatures verified by independent hash, codec, polynomial and norm calculations")
    print("Both degrees, context lengths 0/1/70/135/255, message lengths 0/135/136/137/273")
    print("C accepted eight extra output-buffer bytes and preserved all eight in every case")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("keys", type=Path)
    args = parser.parse_args()
    run(c.CDLL(str(args.library.resolve())), args.keys)
