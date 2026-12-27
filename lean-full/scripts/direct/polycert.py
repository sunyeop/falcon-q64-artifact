"""Witness generator and integer mirror of Cert.DirectWeight.check (rate form).

D(r) = p(r) * S_n(lhat r) - 1, p(r) = sum a_j r^j / 2^coeffExp, lhat = rate / 2^rateExp,
S_n(y) = sum_{m<=n} y^m/m!. Substitution r = (1+t)/2. Chebyshev witness at scale 2^chebExp.
"""
from fractions import Fraction
from math import factorial
from mpmath import mp, mpf, log
import sys

mp.prec = 400
C = [18446744073709550324, 399572145162490215, 4327536027821671, 31246030782652,
     169195038448, 725120990]
coeffs = [(-1)**i * c for i, c in enumerate(C)]
coeffExp = 64
rateExp = int(sys.argv[1]) if len(sys.argv) > 1 else 72
taylor = int(sys.argv[2]) if len(sys.argv) > 2 else 9
chebExp = int(sys.argv[3]) if len(sys.argv) > 3 else 110
rate = int(mp.nint(log(2)/32 * mpf(2)**rateExp))


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pmul(p, q):
    if not p:
        return []
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def onePlusPow(i):
    p = [1]
    for _ in range(i):
        p = pmul(p, [1, 1])
    return p


def chebs(k):
    T = [[1], [0, 1]]
    while len(T) <= k:
        T.append(padd([0] + [2*a for a in T[-1]], [-a for a in T[-2]]))
    return T


n = taylor
taylorRate = [rate**m * 2**(rateExp*(n-m)) * (factorial(n)//factorial(m)) for m in range(n+1)]
dPoly = padd(pmul(coeffs, taylorRate), [-(2**coeffExp * factorial(n) * 2**(rateExp*n))])
N = len(dPoly) - 1
den2 = 2**coeffExp * factorial(n) * 2**(rateExp*n) * 2**N
qPoly = []
for i, z in enumerate(dPoly):
    qPoly = padd(qPoly, [z * 2**(N-i) * a for a in onePlusPow(i)])
# exact Chebyshev coefficients of Q/den2 (rational), by back substitution from the top degree
T = chebs(N)
rem = [Fraction(a, den2) for a in qPoly]
d = [Fraction(0)]*(N+1)
for k in range(N, -1, -1):
    lead = T[k][k]
    d[k] = rem[k] / lead if k < len(rem) else Fraction(0)
    rem = [rem[i] - d[k]*(T[k][i] if i < len(T[k]) else 0) for i in range(len(rem))]
assert all(x == 0 for x in rem)
cheb = [round(x * 2**chebExp) for x in d]
gPoly = []
for k, c in enumerate(cheb):
    gPoly = padd(gPoly, [c*a for a in T[k]])
residual = padd([2**chebExp * a for a in qPoly], [-den2*a for a in gPoly])
absSum = lambda p: sum(abs(a) for a in p)
approxNum = absSum(cheb)*den2 + absSum(residual)
approxDen = 2**chebExp * den2
mNum, mDen = absSum(coeffs), 2**coeffExp
tailNum = rate**(n+1) * (n+2)
tailDen = 2**(rateExp*(n+1)) * factorial(n+1) * (n+1)
bound = Fraction(approxNum, approxDen) + Fraction(mNum, mDen)*Fraction(tailNum, tailDen)
print("rate", rate, "rateExp", rateExp, "taylor", n, "N", N)
print("lhat - ln2/32 = %s" % mp.nstr(mpf(rate)/mpf(2)**rateExp - log(2)/32, 5))
print("cheb", cheb)
print("sum|d_k| exact = %s 2^%.4f" % (float(sum(abs(x) for x in d)), float(log(mpf(sum(abs(x) for x in d).numerator)/sum(abs(x) for x in d).denominator, 2))))
print("bound = %.6e = 2^%.4f" % (float(bound), float(log(mpf(bound.numerator)/bound.denominator, 2))))
print("residual absSum / approxDen = %.3e" % float(Fraction(absSum(residual), approxDen)))
print("tail part = %.3e" % float(Fraction(mNum, mDen)*Fraction(tailNum, tailDen)))
