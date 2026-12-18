"""Exact rational checks for Under the bend. Python 3, standard library only.

This checks scalar inequalities, including the eleven small degrees. It is
not a formal proof of the analytic lemmas. Do not run with assertions off.
"""

from fractions import Fraction as F
from math import isqrt


class Poly:
    """Coefficient lists, starting at degree zero. All arithmetic is rational."""

    def __init__(self, *v):
        self.v = tuple(map(F, v))

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        a, b = self.v, other.v
        d = max(len(a), len(b))
        return Poly(
            *(i + j for i, j in zip(a + (0,) * (d - len(a)), b + (0,) * (d - len(b)), strict=True))
        )

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(*(i * other for i in self.v))
        a, b = self.v, other.v
        r = [F()] * (len(a) + len(b) - 1)
        for i, k in enumerate(a):
            for j, l in enumerate(b):
                r[i + j] += k * l
        return Poly(*r)

    __rmul__ = __mul__

    def __pow__(self, p):
        v = Poly(1)
        for _ in range(p):
            v = v * self
        return v

    def mean(self, n):
        return sum(c * n / (n + j) for j, c in enumerate(self.v))


def reciprocal(y):
    # 1/(1+y) <= U on 0<=y<=1. (1+y) U = 1+y*((1-y)/2)^4.
    z = (1 + (-1) * y) * F(1, 2)
    u = Poly(1)
    for _ in range(4):
        u = F(1, 2) + z * u
    assert ((1 + y) * u).v == (1 + y * z**4).v
    return u


def lower(n):
    r = Poly(0, 1)
    c = F(n, n + 2)
    B = (r * r + (-c)) ** 2 * (1 / (1 - c * c)) * sum(r ** (4 * j) for j in range((n - 1) // 2))
    w = (3 + (-1) * r * r) * F(1, 2)
    return w.mean(n) ** 2 / (w * (1 + B)).mean(n)


def upper(n, b):
    t = F(2 * n - 1, 2 * n + 1)
    assert t <= b < 1
    r = Poly(0, 1)
    D = ((r + (-t)) * reciprocal(t * r)) ** 2
    hh = ((1 + (-1) * r) * reciprocal(r)) ** 2
    ell = (1 - b * b) / (2 * b * b)
    return (2 * reciprocal(r * r) * (D + ell * hh * (1 + D))).mean(n) * 2 * b / (1 - b)


PL, PU = F("3.14159"), F("3.14160")


def ceil_sqrt(y):
    t = 1000000
    z = 1 + isqrt(y.numerator * t * t // y.denominator)
    assert F(z, t) ** 2 >= y
    return F(z, t)


def constants(n, L, harmonic):
    s = L / n
    X = 1 / (1 - s * s / 2)
    Xp = (n + F(1, 2)) * X + s * X * X / 2
    D = 2 * n + 1 + X
    tail = (
        2
        / PL
        * (
            F(2 * n + 1, 2 * n * (n + 1))
            + ceil_sqrt(2 / (1 - s)) / (n * (n + 2))
            + s / (n * (n + 1))
        )
    )
    d2 = (D + s * (4 * harmonic + 2 * PU)) / PL + tail
    d3 = (n * (n + 1) + Xp + s * D + 2 * PU + 4 * harmonic) / PL
    return tail * n, d2 / n, d3 / n**2


def root_below(t, k):
    lo, hi = 0, 10000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if F(mid, 1000) ** k < t:
            lo = mid
        else:
            hi = mid
    ans = F(lo, 1000)
    assert ans**k < t
    return ans


def span(e, d, x, y):
    return root_below(4 * e / (e + d + x), 2) + root_below(24 * e / (e + d + y), 3)


def parameters(n):
    d, L = ("0.60", "1.11") if n == 3 else ("0.66", "1.16") if n == 5 else ("0.72", "1.21")
    d, L = F(d), F(L)
    assert d < L**2 / 2 - L**4 / (24 * n * n)
    assert 2 * L * (n + 1) < PL * n
    return 1 - d / (n * n), L


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(" n    upper J    lower center   lower span    2L")
    for n in range(3, 25, 2):
        b, L = parameters(n)
        j = upper(n, b)
        e = lower(n)
        a = span(e / PU, *constants(n, L, sum(F(1, k) for k in range(1, n + 1))))
        assert j < e and a > 2 * L
        print(
            f"{n:2d}   {int(1000 * j) + 1:4d}       {int(1000 * e):4d}         {int(1000 * a)}        {int(2000 * L)}"
        )
    n = 25
    b, L = parameters(n)
    # Large-n comparison, replacing log(3) by 1.10, log(25) by 3.25.
    loss = F(1, n + 1) + (F("1.10") - F(4, 9)) / 4
    assert 1 / (1 + loss) > F(".82")
    assert F(".82") / PU > F(".26")
    assert F(n * n, (n - 1) * (n - 2)) / (2 * F(".72")) * (1 + 2 * (1 - b * b) / b**2) < F(".80")
    d, x, y = constants(n, L, F("4.25"))
    assert d < F(".67") and x < F(".70") and y < F(".37")
    a = span(F(".26"), F(".67"), F(".70"), F(".37"))
    assert a > 2 * L
    print("n >= 25, upper J < .80, lower center > .82, lower span >=", a, "> 2.42")


if __name__ == "__main__":
    check()
