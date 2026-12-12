"""Re-encode the same test keys for the CRYPTO implementation."""
import hashlib


def unpack(block, count, bits):
    packed = int.from_bytes(block, "little")
    return [(packed >> (i * bits)) & ((1 << bits) - 1) for i in range(count)]


def pack_big(values, bits):
    word = 0
    for value in values:
        word = (word << bits) | value
    return word.to_bytes(len(values) * bits // 8, "big")


def ntt(a, w, q):
    if len(a) == 1:
        return a
    even = ntt(a[::2], w * w % q, q)
    odd = ntt(a[1::2], w * w % q, q)
    low, high = [], []
    power = 1
    for left, right in zip(even, odd):
        low.append((left + power * right) % q)
        high.append((left - power * right) % q)
        power = power * w % q
    return low + high


def convert(n, key, folder, secret, public):
    bits = {512: 6, 1024: 5}[n]
    size = n * bits // 8
    if len(secret) != 1 + 2 * size + n + 64 or hashlib.shake_256(public).digest(64) != secret[-64:]:
        raise ValueError("Test key or public-key binding is invalid")
    fields = [secret[1 + k*size:1 + (k+1)*size] for k in range(2)]
    converted = secret[:1] + b"".join(pack_big(unpack(x, n, bits), bits) for x in fields) + secret[1 + 2*size:-64]
    sk, pk = folder / f"sk{n}_{key}", folder / f"pk{n}_{key}"
    sk.write_bytes(converted)
    q = 12289
    logn = n.bit_length() - 1
    psi = pow(7, 1024 // n, q)
    evaluations = unpack(public[1:], n, 14)
    natural = [evaluations[int(format(i, f"0{logn}b")[::-1], 2)] for i in range(n)]
    coefficients = ntt(natural, pow(psi, -2, q), q)
    h = [v * pow(n, -1, q) * pow(psi, -i, q) % q for i, v in enumerate(coefficients)]
    pk.write_bytes(public[:1] + pack_big(h, 14))
    return sk, pk
