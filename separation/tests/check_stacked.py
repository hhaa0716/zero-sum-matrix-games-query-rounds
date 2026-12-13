"""Exact finite checks for the labelled superposed-chain test.

Requires Python >= 3.10. All arithmetic is rational. The toy model imposes
the first-order sign mean exactly. It tests the algebra, signs, scale, and
margins, not Gaussian approximation, concentration, or the lower bound.
"""
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt, prod


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def matvec(a, x):
    return [dot(row, x) for row in a]


def walsh(i, j):
    return 1 - 2*((i & j).bit_count() % 2)


def geometry():
    count = 0
    for m, h in ((4, 4), (9, 16), (16, 64)):
        d = m - 1
        inv = [1] + [isqrt(m)]*(d-1) + [1]
        omega = [Q(1, x) for x in inv]
        t = [[inv[b]*(int(b == r-1)-int(b == r)) for b in range(m)]
             for r in range(1, d+1)]
        assert matvec(t, omega) == [0]*d
        assert dot(t[-1], t[-1]) == m+1
        # U and V have orthogonal columns of squared norm h.
        ut = [[walsh(i, j) for j in range(h)] for i in range(m)]
        vt = [[walsh(i+1, j) for j in range(h)] for i in range(d)]
        v = list(zip(*vt, strict=True))
        w = ut[-1]
        # M = VTU^T. Test the transfer (q^T M) W/h = -q^T V_d.
        tu = [[dot(row, col) for col in zip(*ut, strict=True)] for row in t]
        mat = [[dot(row, col) for col in zip(*tu, strict=True)] for row in v]
        assert matvec(mat, w) == [-h*x for x in vt[-1]]
        nonzero = 0
        for k in range(h):
            q = [Q(walsh(k, j), isqrt(h)) for j in range(h)]
            assert dot(q, q) == 1
            qm = [dot(q, col) for col in zip(*mat, strict=True)]
            assert dot(qm, w)/h == -dot(q, vt[-1])
            nonzero += int(dot(qm, w) != 0)
            count += 1
        assert nonzero == 1
    return count


def fourier_product(args):
    # Pair of rational numbers representing prod_j (1 + i*args_j).
    x, y = Q(1), Q(0)
    for a in args:
        x, y = x-y*a, y+x*a
    return x, y


def sign_law():
    lam = Q(1, 64)
    amplitudes = [-3, -1, 1, 3]
    nu = Q(sum(b*b for b in amplitudes), len(amplitudes))
    freq = Q(-11, 7)
    words = cases = 0
    for h in range(2, 7):
        for index in range(3):
            w = [((j + index) % 5)-2 for j in range(h)]
            z = [Q((j+1)*(-1)**(j*index), h**2) for j in range(h)]
            calibration = wrong_diag = wrong_mean = 0
            for b in amplitudes:
                mass = four_re = four_im = 0
                for signs in product((-1, 1), repeat=h):
                    prob = prod((1+lam*x*(-5+b*y))/2 for x, y in zip(signs, w, strict=True))
                    assert prob > 0
                    mass += prob
                    y = [x+5*lam for x in signs]
                    sq = dot(z, y)**2
                    diag = sum((a*c)**2 for a, c in zip(z, y, strict=True))
                    calibration += prob*(sq-diag)
                    wrong_diag += prob*sq
                    wrong_mean += prob*(dot(z, signs)**2-dot(z, z))
                    fr, fi = fourier_product(freq*a*c for a, c in zip(z, y, strict=True))
                    four_re += prob*fr
                    four_im += prob*fi
                    words += 1
                assert mass == 1
                assert (four_re, four_im) == fourier_product(
                    freq*a*lam*b*c for a, c in zip(z, w, strict=True))
            scale = nu*lam**2*h*len(amplitudes)
            eta_sq = dot(z, w)**2/h
            correction = sum((a*c)**2 for a, c in zip(z, w, strict=True))/h
            assert calibration/scale == eta_sq-correction
            assert correction > 0
            assert wrong_diag != calibration
            if dot(z, [1]*h)**2 != dot(z, z):
                assert wrong_mean != calibration
            cases += 1
    return {"projections": cases, "sign_words": words}


def margins():
    # Exact rational checks at X = 10^(50k). On |ratio-1| <= 0.01/J,
    # the argument in the strong interval has modulus <= 0.17.
    for k in (1, 2, 4, 8):
        x, j = 10**(50*k), 10**(25*k)
        eps = Q(1, 100*j)
        strong_max = j*(6*eps+Q(1, 10*j)*(1+eps))
        assert strong_max <= Q(17, 100)
        assert (1-strong_max**2/6)**2 > Q(1, 2)
        assert 6-Q(11, 2)*(1+eps) >= Q(2, 5)
        weak = Q(4, x**3)+Q(25, 4*x)
        assert weak < Q(7, x)
        strong = Q(4, 100*10**(33*k))
        threshold = Q(1, 10**(40*k))
        assert strong > Q(3, 2)*threshold
        assert Q(8, x) < threshold/2
    return 4


if __name__ == "__main__":
    print(json.dumps({"walsh_vectors": geometry(), **sign_law(),
                      "margin_cases": margins()}, sort_keys=True))
