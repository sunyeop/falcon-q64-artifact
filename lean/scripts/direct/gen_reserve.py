"""Generate the integer witnesses of Cert/DirectReserve.lean and replay the Nat checks.

Mirrors checks/kernels/direct80.py::group_exponents (order beta, 20 prefix bits,
128 positions, 7 suffixes). Every value printed here is re-checked by the Lean kernel.
"""
P = 256          # DP fixed point 2^-P
MS = 64          # mass / constants scale 2^-MS
K = 1 << 12      # exp(-x) <= (K/(K+x))^K
POS, SUF = 128, 7

def cdiv(x, s):
    return x // (1 << s) + 1   # upward (always one ulp above floor)

def isqrt_up(n):
    from math import isqrt
    r = isqrt(n)
    return r if r*r >= n else r+1

# s_bar = S/2^64 >= 1/sqrt(2*3.141592):  S^2 * 2*3141592 >= 2^128 * 10^6
S = isqrt_up(-(-(2**128 * 10**6) // (2*3141592)))
while S*S*2*3141592 < 2**128*10**6:
    S += 1
assert S*S*2*3141592 >= 2**128*10**6
# c = ratio*vmax*s_bar/(1-2^-40) = (2^36+1)*79*S*2^40 / (2^36*100*2^64*(2^40-1))
cN = (2**36+1)*79*S*2**40
cD = 2**36*100*2**64*(2**40-1)
# per i in 10..18: gq_i/2^64 >= 2*c*(1250K/(1250K+q_i))^K,  q_i = 49(2i-1)^2
gq = {}
for i in range(10, 19):
    q = 49*(2*i-1)**2
    num = 2**MS * 2*cN * (1250*K)**K
    den = cD * (1250*K+q)**K
    g = -(-num // den)
    assert g*den >= num
    gq[i] = g
M = 18 * 2**(MS-20) + sum(gq.values())
print("S =", S)
print("gq =", [gq[i] for i in range(10,19)])
print("M =", M, " mass/unit ~", M/2**(MS-20))

UPCT = {1880: 29, 3072: 13}   # active factor u = UPCT/100: A = exp((beta-1) u 2^-77)

def consts(beta):
    # a/2^P >= 1/(1-x) >= exp(x), x=(beta-1)u/2^77, u=k/100 :  2^P*(100*2^77) <= a*(100*2^77-(beta-1)k)
    k = UPCT[beta]; Dn = 100*2**77; un = (beta-1)*k
    a = -(-(2**P*Dn) // (Dn-un))
    assert 2**P*Dn <= a*(Dn-un)
    # h/2^P >= 36/2^20 (1+2^-36)^(beta-1)
    hn = 36*(2**36+1)**(beta-1)*2**P
    hd = 2**20*2**(36*(beta-1))
    h = -(-hn // hd)
    assert hn <= h*hd
    # e/2^P >= a/2^P + ((r+5M/2^64)^beta - r^beta)/5, r = (2^64+2^28)/2^64
    r = 2**64+2**28
    dn = ((r+5*M)**beta - r**beta)*2**P
    dd = 5*2**(64*beta)
    e = a + -(-dn // dd)
    assert dn <= 5*(e-a)*2**(64*beta)
    assert h <= a <= e
    return a, h, e

def dp(a, h, e):
    v = [2**P]*(SUF+1)
    for _ in range(POS):
        v = [cdiv(e*v[0], P)] + [cdiv((a-h)*v[j] + h*v[j-1], P) for j in range(1, len(v))]
    return v

import math
for beta in (1880, 3072):
    a, h, e = consts(beta)
    v = dp(a, h, e)
    m = POS*(beta-1)
    D = (v[SUF]-2**P)//m + 1          # least D with F7 < 2^P + m D
    assert v[SUF] < 2**P + m*D and not v[SUF] < 2**P + m*(D-1)
    print(f"beta={beta}: a={a}\n h={h}\n e={e}\n deltaNum={D}")
    print("  s = -log2(D/2^P) =", -(math.log2(D)-P))
    t = int(-(math.log2(D)-P)*1000)
    while not (D**1000 * 2**t < 2**(1000*P)): t -= 1
    while D**1000 * 2**(t+1) < 2**(1000*P): t += 1
    print("  certified s >= t/1000, t =", t)
