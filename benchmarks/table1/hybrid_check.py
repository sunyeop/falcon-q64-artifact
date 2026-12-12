"""Independent checks of the Pornin+SamplerZAC (H) diagnostic trace.

For the trace written by `hybrid_diag run` (H diagnostic build) this module
recomputes, with hashlib and the Python leaf model only:
  * the hedge of Pornin's signer: mu = SHAKE256(hashed public key || 0x00 ||
    0x00 || message)[0:64], hedge = SHAKE256("20261008" || SHAKE256(f || g)[0:40]
    || mu || entropy)[0:40], with the message and entropy of sign_only.c;
  * per attempt j (Pornin's one-byte counter) the stream SHAKE256(hedge || j):
    the 40-byte nonce and the 376-byte blocks that follow it, block by block,
    against the recorded nonce and the recorded raw blocks;
  * the schedule: attempts numbered 0, 1, ...; n pairs and n/64 blocks per
    attempt; pair k of an attempt at slot k mod 64, a refill at slot 0 and nowhere else
    (so at the start of each attempt and of each walk, n/2 being a multiple
    of 64); the signature's nonce is the last attempt's nonce;
  * every pair: floor and fraction of both completed centers, the projection
    of the stored width on [V-, V+], the two draws of the model on the
    recomputed block at that slot, the integers before narrowing and the
    reserve counter after the draw (reset to 0 at each block);
  * ranges: no width projection for these keys, integers within int16 before
    narrowing, every signature verified.
make_cases and check_cases build and check synthetic adapter inputs (negative
centers, fractions next to one half, widths at and beyond V- and V+, and
blocks whose draws exhaust the seven reserve words).
"""
import hashlib
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import samplerzac_model as model  # noqa: E402

M64 = (1 << 64) - 1
VBOUNDS = {9: (10545473239735499730, 14436202808370926194), 10: (10379392415608314711, 14208846822994440428)}
SIG_BYTES = {512: 666, 1024: 1280}
FIELD_BITS = {512: 6, 1024: 5}


def shake(data, n):
    return hashlib.shake_256(data).digest(n)


def inputs(r, k):
    msg = bytes((r >> (8 * j)) & 0xff for j in range(4))
    seed = bytes((67 * r + 17 * k + 103 * j + (r >> 8)) & 0xff for j in range(40))
    return msg, seed


def hedge(sk, n, msg, seed):
    flen = n * FIELD_BITS[n] // 8
    hashed_fg = shake(sk[1:1 + 2 * flen], 40)
    mu = shake(sk[-64:] + b"\x00\x00" + msg, 64)
    return shake(b"20261008" + hashed_fg + mu + seed, 40)


def rx_parts(w0, w1, w2):
    floor = w2 - (1 << 32) if w2 >> 31 else w2
    return floor, (w1 << 32) | w0


def projected_width(leaf, logn):
    top, v = rx_parts(*leaf)
    lo, hi = VBOUNDS[logn]
    if top > 0:
        return hi, True
    if top < 0:
        return lo, True
    return min(max(v, lo), hi), not (lo <= v <= hi)


def model_pair(block, logn, slot, t0, t1, leaf, used):
    prefixes, reserve = block
    width, projected = projected_width(leaf, logn)
    out = []
    for j, t in enumerate((t0, t1)):
        floor, frac = rx_parts(*t)
        off, used = model.draw(width, frac, model.descriptor(prefixes[2 * slot + j], logn), reserve, used)
        out.append(floor + off)
    return out, used, projected


def parse(trace):
    """Signatures as dicts: degree, key, round, verified, attempts [(counter, nonce, blocks, pairs)]."""
    sigs, key, cur = [], None, None
    for line in Path(trace).read_text().splitlines():
        f = line.split()
        if f[0] == "K":
            key = (int(f[1]), int(f[2]))
        elif f[0] == "M":
            cur = dict(degree=key[0], key=key[1], round=int(f[1]), attempts=[])
            sigs.append(cur)
        elif f[0] == "A":
            cur["attempts"].append(dict(counter=int(f[1]), nonce=bytes.fromhex(f[2]), blocks=[], pairs=[]))
        elif f[0] == "B":
            cur["attempts"][-1]["blocks"].append(bytes.fromhex(f[1]))
        elif f[0] == "P":
            v = list(map(int, f[1:]))
            cur["attempts"][-1]["pairs"].append(dict(slot=v[0], t0=v[1:4], t1=v[4:7], leaf=v[7:10],
                                                     w=v[10:12], reserve=v[12]))
        elif f[0] == "S":
            cur["verified"] = f[1] == "1"
    return sigs


def check_trace(trace, signatures, keydir, keys, rounds, reject_first):
    """Raise SystemExit on the first mismatch; return counts."""
    sigs = parse(trace)
    if len(sigs) != len(keys) * rounds:
        raise SystemExit(f"trace has {len(sigs)} signatures, expected {len(keys) * rounds}")
    stream = Path(signatures).read_bytes()
    at, counts = 0, dict(signatures=0, attempts=0, retried=0, blocks=0, pairs=0, draws=0, equal_rows=0,
                         exhausted=0, negative_centers=0, max_abs_integer=0, projected=0)
    by_key = {}
    for s in sigs:
        by_key.setdefault((s["degree"], s["key"]), []).append(s)
    for n, k in keys:
        logn = n.bit_length() - 1
        sk = (Path(keydir) / f"case_{n}_{k:02}/key_{n}.bin").read_bytes()
        at += (3 * logn + 25) * n + 105
        for s in by_key[(n, k)]:
            where = f"n={n} key={k} round={s['round']}"
            sig = stream[at:at + SIG_BYTES[n]]
            at += SIG_BYTES[n]
            if not s.get("verified"):
                raise SystemExit(f"{where}: signature not verified")
            msg, seed = inputs(s["round"], k)
            h = hedge(sk, n, msg, seed)
            atts = s["attempts"]
            if [a["counter"] for a in atts] != list(range(len(atts))) or not atts:
                raise SystemExit(f"{where}: attempt counters {[a['counter'] for a in atts]}")
            if reject_first and len(atts) < 2:
                raise SystemExit(f"{where}: attempt 0 was not rejected")
            if sig[1:41] != atts[-1]["nonce"]:
                raise SystemExit(f"{where}: the signature's nonce is not that of the last attempt")
            for a in atts:
                blocks = n // 64
                expected = shake(h + bytes([a["counter"]]), 40 + 376 * blocks)
                if a["nonce"] != expected[:40]:
                    raise SystemExit(f"{where} attempt {a['counter']}: nonce differs from SHAKE256(hedge || counter)")
                if len(a["blocks"]) != blocks or len(a["pairs"]) != n:
                    raise SystemExit(f"{where} attempt {a['counter']}: {len(a['blocks'])} blocks, {len(a['pairs'])} pairs")
                for b in range(blocks):
                    if a["blocks"][b] != expected[40 + 376 * b:40 + 376 * (b + 1)]:
                        raise SystemExit(f"{where} attempt {a['counter']} block {b}: bytes differ from the stream")
                used = 0
                block = None
                for i, p in enumerate(a["pairs"]):
                    if p["slot"] != i % 64:
                        raise SystemExit(f"{where} attempt {a['counter']} pair {i}: slot {p['slot']}")
                    if p["slot"] == 0:
                        block = model.unpack_block(expected[40 + 376 * (i // 64):40 + 376 * (i // 64 + 1)])
                        used = 0
                    before = used
                    (z0, z1), used, projected = model_pair(block, logn, p["slot"], p["t0"], p["t1"], p["leaf"], used)
                    if [z0, z1] != p["w"] or used != p["reserve"]:
                        raise SystemExit(f"{where} attempt {a['counter']} pair {i}: model {z0, z1, used}, "
                                         f"trace {p['w']}, reserve {p['reserve']}")
                    for z in (z0, z1):
                        if not -32768 <= z <= 32767:
                            raise SystemExit(f"{where}: integer {z} outside int16 before narrowing")
                        counts["max_abs_integer"] = max(counts["max_abs_integer"], abs(z))
                    counts["projected"] += projected
                    counts["equal_rows"] += used - before
                    counts["exhausted"] += used > 7
                    counts["negative_centers"] += sum(rx_parts(*t)[0] < 0 for t in (p["t0"], p["t1"]))
                counts["blocks"] += blocks
                counts["pairs"] += n
                counts["draws"] += 2 * n
            counts["signatures"] += 1
            counts["attempts"] += len(atts)
            counts["retried"] += len(atts) > 1
    if counts["projected"]:
        raise SystemExit(f"{counts['projected']} width projections for keys whose stored widths lie in [V-, V+]")
    return counts


def make_cases(path, seed=20261207):
    """Synthetic adapter inputs; returns the expected results."""
    rng = random.Random(seed)
    lines, expected = [], []
    for logn in (9, 10):
        lo, hi = VBOUNDS[logn]
        starts = model.STARTS[logn]
        for case in range(12):
            prefixes = [rng.getrandbits(20) % (64 * 16384) for _ in range(128)]
            reserve = [rng.getrandbits(64) for _ in range(7)]
            pairs = []
            for slot in range(1, 64):
                fracs = []
                for j in range(2):
                    kind = rng.randrange(6)
                    if kind == 0:
                        frac = (1 << 63) + rng.choice((-1, 0, 1))
                    elif kind == 1:
                        frac = rng.choice((0, 1, M64))
                    else:
                        frac = rng.getrandbits(64)
                    fracs.append(frac)
                floors = [rng.choice((-40, -2, -1, 0, 1, 2, 37)) for _ in range(2)]
                width_kind = rng.randrange(8)
                if width_kind == 0:
                    leaf = (lo & 0xffffffff, lo >> 32, 0)
                elif width_kind == 1:
                    leaf = (hi & 0xffffffff, hi >> 32, 0)
                elif width_kind == 2:
                    v = lo - 1 - rng.getrandbits(40)
                    leaf = (v & 0xffffffff, v >> 32, 0)
                elif width_kind == 3:
                    v = hi + 1 + rng.getrandbits(40)
                    leaf = (v & 0xffffffff, v >> 32, 0)
                elif width_kind == 4:
                    leaf = (rng.getrandbits(32), rng.getrandbits(32), rng.choice((1, 0xffffffff)))
                else:
                    v = rng.randrange(lo, hi + 1)
                    leaf = (v & 0xffffffff, v >> 32, 0)
                width, _ = projected_width(leaf, logn)
                # In the first slots of every case, choose prefixes on the
                # equality row, so the case reads and then exhausts the reserve.
                if slot <= 6:
                    for j in range(2):
                        for jj in rng.sample(range(36), 36):
                            off = model.interval_offset(jj)
                            top, _ = model.endpoint(width, fracs[j], off & 0xff)
                            size = 64 * ((starts[jj + 1] if jj < 35 else 16384) - starts[jj])
                            if top < size:
                                prefixes[2 * slot + j] = 64 * starts[jj] + top
                                break
                ts = [((f & 0xffffffff), f >> 32, fl & 0xffffffff) for f, fl in zip(fracs, floors)]
                pairs.append((slot, ts[0], ts[1], leaf))
            raw = model.pack_block(prefixes, reserve)
            lines.append(f"C {logn} {raw.hex()}")
            block = model.unpack_block(raw)
            used = 0
            for slot, t0, t1, leaf in pairs:
                lines.append("Q " + " ".join(map(str, (slot, *t0, *t1, *leaf))))
                (z0, z1), used, _ = model_pair(block, logn, slot, t0, t1, leaf, used)
                expected.append((z0, z1, used))
    Path(path).write_text("\n".join(lines) + "\n")
    return expected


def check_cases(expected, results):
    got = []
    for line in Path(results).read_text().splitlines():
        _, z0, z1, used = line.split()
        got.append((int(z0), int(z1), int(used)))
    if got != expected:
        bad = next(i for i, (a, b) in enumerate(zip(got, expected)) if a != b) if len(got) == len(expected) else None
        raise SystemExit(f"synthetic adapter results differ from the model (first at {bad}, {len(got)} of {len(expected)})")
    return dict(calls=len(got), draws=2 * len(got), max_reserve=max(u for _, _, u in got),
                exhausted=sum(u > 7 for _, _, u in got))
