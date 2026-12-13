"""Finite checks for the sparse-slack estimator, using exact arithmetic."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod
from random import Random
import json


def certificates():
    # Payoffs and true strategies in units 1/2. Work with signed mass-one
    # candidates in the same units, and scores in units 1/4.
    trials = valid = false_low = false_high = 0
    for a, b, c, d in product(range(3), repeat=4):
        for r, s in product(range(3), repeat=2):
            row = (a*s+b*(2-s), c*s+d*(2-s))
            col = (a*r+c*(2-r), b*r+d*(2-r))
            u = max(row)
            if u != min(col):
                continue
            for i, j, v in product(range(-2, 5), range(-2, 5), range(5)):
                xok = all(p >= 0 or h == u for p, h in zip((i, 2-i), row))
                yok = all(p >= 0 or h == u for p, h in zip((j, 2-j), col))
                xcol = (a*i+c*(2-i), b*i+d*(2-i))
                yrow = (a*j+b*(2-j), c*j+d*(2-j))
                ex = max(0, v-min(xcol))
                ey = max(0, max(yrow)-v)
                trials += 1
                if xok and yok:
                    assert u-ey <= v <= u+ex
                    valid += 1
                if xcol == yrow == (v, v) and v != u:
                    assert not (xok and yok)
                    false_low += int(v < u and xok)
                    false_high += int(v > u and yok)
    # A=((1/2,1),(0,0)), x=e_2, y=(2,-1) gives both signed equalities
    # at zero despite the true value 1/2. Complement-transpose reverses it.
    assert false_low and false_high
    return dict(certificates=trials, signed_ok=valid,
                missing_column_sign=false_low, missing_row_sign=false_high)


def correction():
    rng = Random(260913)
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))
    def sub(x, y):
        return [a-b for a, b in zip(x, y)]
    def mv(A, x):
        return [dot(row, x) for row in A]
    def system(M, k):
        # Right projection onto the subspace fixing k coordinates and mass.
        A = [[F(0)]*k+[x-sum(z[k:])/(4-k) for x in z[k:]] for z in M]
        return [[F(0)]*4+row for row in A]+[[-x for x in col]+[F(0)]*4
                                             for col in zip(*A)]
    def solve(A, b):
        B = [row+[v] for row, v in zip(A, b)]
        for i in range(len(B)):
            B[i] = [x/B[i][i] for x in B[i]]
            for j in range(len(B)):
                if j != i:
                    B[j] = sub(B[j], [B[j][i]*x for x in B[i]])
        return [row[-1] for row in B]
    rejected = 0
    for trial in range(72):
        k = trial % 3
        M = [[F(rng.randint(-1, 1), 2) for _ in range(4)] for _ in range(4)]
        M0 = [[2*x*rng.randrange(2) for x in z] for z in M]
        G, G0 = system(M, k), system(M0, k)
        # ||M-M0||_F <= L=2. R=D^{-1}=LI+G0.
        R = [[x+2*(i == j) for j, x in enumerate(z)] for i, z in enumerate(G0)]
        w, f = [[F(rng.randint(-4, 4), 5) for _ in range(8)] for _ in range(2)]
        e = solve(R, sub(mv(G, w), f))
        residual = sub(mv(G, sub(w, e)), f)
        assert residual == sub(mv(R, e), mv(G, e))
        assert dot(residual, residual) <= 16*dot(e, e)
        rejected += int(residual != sub(mv(G, w), f))
    assert rejected > 0
    return dict(corrections=72, omission_changes_residual=rejected)


def subspace():
    # F=span(1,h), where h is nonnegative and dense. Hold P_F y=P_F u.
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))
    def center(v):
        return [a-F(sum(v), len(v)) for a in v]
    n = omitted = negative = 0
    for abc in product((1, 2, 3), repeat=3):
        h = (0, *abc)
        q = center(h)
        for z in product((-1, 0, 1), repeat=4):
            r = center(z)
            d = dot(q, r)/dot(q, q)
            for u in [(1, 0, 0, 0), [F(1, 4)]*4]:
                y = [a+b-d*c for a, b, c in zip(u, r, q)]
                assert sum(y) == 1 and dot(h, y) == dot(h, u) >= 0
                negative += int(min(y) < 0)
                omitted += int(dot(h, u)+dot(h, r) < 0)
                n += 1
    assert omitted and negative
    return dict(subspace=n, signed_off_subspace=negative, missing_pin=omitted)


def polarization():
    # Noncommuting 2x2 words with affine endpoints and scalar padding.
    rng = Random(213)
    n = 0
    for m in range(2, 7):
        X = [tuple(rng.randrange(-3, 4) for _ in range(4))+(1,) for _ in range(m)]
        for b in range(2, m+1):
            def word(Y):
                a, _, _, d, s = Y[0]
                u, v = a+s, d-s
                for a, e, f, d, s in Y[1:b-1]:
                    u, v = u*a+v*f, u*e+v*d
                _, e, f, _, s = Y[b-1]
                return (u*(e+s)+v*f)*prod(y[-1] for y in Y[b:])
            lhs = sum(word(Y) for Y in permutations(X))
            rhs = 0
            for signs in product((-1, 1), repeat=m):
                z = [sum(a*b for a, b in zip(row, signs)) for row in zip(*X)]
                rhs += prod(signs)*word([z]*m)
            assert lhs*2**m == rhs
            n += 1
    return dict(polarized_words=n)


if __name__ == "__main__":
    print(json.dumps({**certificates(), **correction(), **subspace(),
                      **polarization()}, sort_keys=True))
