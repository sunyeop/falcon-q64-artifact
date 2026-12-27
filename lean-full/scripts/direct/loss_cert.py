# Earlier Cert/DirectLoss.lean calculation with a budget of attempts.
# See FalconQ64/Cert/FullQueryLoss.lean for the adaptive signing-query bounds.
#   loss = (1-ab) lam + N (ab X/2^180 + ab 2^lam eps + b 2n delta) / ln 2,  N = 2^64 attempts,
#   delta = 2^(-k/1000) replaced by the least D / 2^256 >= delta, ln 2 by 0.6931471803 (lower bound).
from fractions import Fraction as Fr
import decimal


def up_root(k):
    # least D with D^1000 * 2^k >= 2^(256*1000), i.e. D >= 2^(256 - k/1000)
    decimal.getcontext().prec = 200
    D = int(decimal.Decimal(2) ** (decimal.Decimal(256) - decimal.Decimal(k) / 1000)) - 2
    while D**1000 * 2**k < 2**256000:
        D += 1
    while (D - 1)**1000 * 2**k >= 2**256000:
        D -= 1
    return D


L2 = Fr(6931471803, 10**10)
X = {512: 1420979548759274098458715218968721, 1024: 9278510381281497194449773798738517}
for n, beta, gamma, k, lam, e in [(512, 1880, 5120, 78769, 128, 871),
                                  (1024, 3072, 1664, 79873, 256, 870)]:
    D = up_root(k)
    a = Fr(gamma - 1, gamma)
    b = Fr(beta - 1, beta)
    N = 2**64
    val = (1 - a * b) * lam + N * (a * b * Fr(X[n], 2**180) + a * b * Fr(2**lam, 2**e)
                                   + b * 2 * n * Fr(D, 2**256)) / L2
    print(n, "D =", D, "loss <=", float(val),
          "1e7 ceil:", -(-val.numerator * 10**7 // val.denominator))
