from flint import arb, ctx
ctx.prec = 200

def interval(score, distance):
    cut = 1423 if distance >= 1 << 62 else 1499
    first = 7900406147850300 if score >= 60 else 6758148723548184
    word = 9250964454994370 if score >= 450 else first
    field = lambda i: (word >> (12*i)) & 4095
    pos = sum(1 for i in (1,2,3) if score >= field(i))
    index = score if score < 24 else (word >> 48) + pos
    code = score if score < 24 else field(pos)
    return (35, cut) if score >= cut else (index, code)

for w in (6758148723548184, 7900406147850300, 9250964454994370):
    print([ (w >> (12*i)) & 4095 for i in range(4)], w >> 48)

eps = 2**(-arb(4554)/100)
vmin, vmax = arb(56)/100, arb(79)/100
for cut, dist0, dl, dh in ((1499, 0, arb(0), arb(1)/4), (1423, 1 << 62, arb(1)/4, arb(1)/2)):
    counts, starts = [0]*36, {}
    for s in range(2048):
        i, c = interval(s, dist0)
        assert 0 <= i < 36 and starts.setdefault(i, c) == c and s == c + counts[i]
        counts[i] += 1
    print("cut", cut, "counts", counts, sum(counts))
    print("  starts", [starts[i] for i in range(36)])
    worst = None
    for slot, count in enumerate(counts):
        k = 18 - slot//2
        dist = k - dh if slot % 2 else k + dl
        v = (1/dist).max(vmin).min(vmax)
        p = v/(2*arb.pi()).sqrt()*(-(v*dist)**2/2).exp()
        ratio = p*(1+eps)/(arb(count)/2048)
        # global bound 1/(d sqrt(2 pi e))
        g = 1/(dist*(2*arb.pi()).sqrt())*(-arb(1)/2).exp()
        print(f"  slot {slot:2d} k={k:2d} count={count:4d} ratio={float(ratio.mid()):.6f}  globalratio={float((g*(1+eps)/(arb(count)/2048)).mid()):.4f} v*={float(v.mid()):.3f}")
