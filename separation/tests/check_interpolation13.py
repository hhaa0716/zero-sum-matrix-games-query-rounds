"""Independent finite tests for two-stage interpolation, using rationals.

The examples keep the Chebyshev geometry but change cosh parameters and the
outer scale to permit exact arithmetic. They test identities and signs, not
the asymptotic statement. The affine exponent comparisons at the end use
the manuscript's actual numerical constants.
"""
from fractions import Fraction as Q
from math import prod, isqrt


def weights(nodes, z):
    return {u: prod((z - v) / (u - v) for v in nodes if v != u)
            for u in nodes}


def grid(m):
    # cos(j*pi/m), m <= 3
    return {1: (Q(1), Q(-1)), 2: (Q(1), Q(0), Q(-1)),
            3: (Q(1), Q(1, 2), Q(-1, 2), Q(-1))}[m]


def root(x):
    y = Q(isqrt(x.numerator), isqrt(x.denominator))
    assert y*y == x
    return y


def trial(d, L, narrow, scale):
    # 25/24 gives the roots 1, 5, 7 for L = 2.
    c = Q(25, 24)
    za = Q(65, 16)
    inner = [(-12 + x if narrow else 8 * (x - za) / (za - 1))
             for x in grid(d)]
    lo, hi = (-13, -11) if narrow else (-16, -8)
    assert all(lo <= x <= hi for x in inner)
    w = {sign * scale * root((c - x) / (c - 1)): y / 2
         for x, y in weights(grid(L), c).items() for sign in (-1, 1)}
    for k in range(2 * L + 2):
        assert sum(y * x**k for x, y in w.items()) == int(k == 0)
    along = weights(inner, Q(0))
    om = {}
    for x, wx in w.items():
        factors = {a: 1 - x/a for a in inner}
        A = prod(factors.values())
        om[x] = wx / A
        for a, ell in weights(inner, x).items():
            assert ell/A == along[a]/factors[a]
            assert abs(ell/A) <= abs(along[a])
    for a in inner:
        om[a] = along[a] - sum(om[x] * weights(inner, x)[a] for x in w)
    assert om == weights([*inner, *w], Q(0))
    h = len(om)
    assert h == 2 * L + d + 3
    if d % 2:
        assert h % 2 == 0
    assert om[hi] > 1  # endpoint mass before normalization
    for k in range(h):
        assert sum(y * x**k for x, y in om.items()) == int(k == 0)
    assert -sum(y * x**h for x, y in om.items()) == prod(-x for x in om)
    weak = {x:y for x, y in om.items() if y > 0}
    strong = {x:-y for x, y in om.items() if y < 0}
    strong[Q(0)] = Q(1)
    Z = sum(weak.values())
    assert Z == sum(strong.values()) == (1 + sum(map(abs, om.values()))) / 2
    assert 0 not in weak and Z >= 1
    # Negative control: dropping the correction would break exactness.
    broken = {**along, **{x:om[x] for x in w}}
    assert any(sum(y * x**k for x, y in broken.items()) != int(k == 0)
               for k in range(h))
    return h


def exponents():
    # D >= 10^6 and |d-D/1000| <= 1. Use log(32)<4 and log(2)<1.
    D = 10**6
    # Outer logarithm <= 96000 + (1-7996)D/1000.
    assert 96000 * 1000 <= (7995 - 6000) * D
    # Inner (even narrow): 1 + (1 + exp(D/1000)) exp(4d).
    # Its logarithm is <= 2 + D/1000 + 4*(D/1000+1).
    assert 6000 <= (100 - 5) * D


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    hs = [trial(d, L, narrow, scale) for d in (1,2,3) for L in (1,2)
          for narrow in (False,True) for scale in (32,64,128)]
    exponents()
    print(f"{len(hs)} grids, {sum(hs)} matching moments, "
          f"{len(hs)} first discrepancies, {sum(h%2==0 for h in hs)} even cases, "
          f"{len(hs)} negative controls and both exponent comparisons passed.")
