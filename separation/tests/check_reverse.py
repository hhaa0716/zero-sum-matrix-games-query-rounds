"""Small checks for the one-batch test on the two specified laws.

Python 3.11+, standard library. Enumerate independent signs with the
linearized means on a toy scale (chosen so each is a valid probability).
This tests the decoder algebra, not the Gaussian Taylor error, concentration,
or convergence of the test on growing inputs.
"""
from fractions import Fraction as Q
from itertools import product
import json
from math import cos, fsum, log, pi, prod, sin


n, h, root, c = 4, 2, 2, Q(1, 16)
r = Q(n, h)
U, V, W = (1, -1, -1, 1), (1, -1), (-1, 1, -1, 1)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q())


def law(table):
    means = [c*z/root for z in table]
    assert all(abs(v) <= 1 for v in means)
    for x in product((-1, 1), repeat=len(means)):
        yield x, prod((1+z*v)/2 for z, v in zip(x, means, strict=True))


def decode():
    def check(table, offset, weights, target, proxy, mutate):
        values = [(offset+dot(weights, x), p) for x, p in law(table)]
        assert sum(p for _, p in values) == 1
        assert sum(y*p for y, p in values) == target
        assert sum((y-target)**2*p for y, p in values) <= proxy
        assert dot(weights, weights) == proxy
        return sum(mutate(y)*p for y, p in values) != target

    counts = [0, 0, 0]
    for u in U:
        counts[0] += check([8-16*u]*h, Q(8, 16), [-root/(16*c*h)]*h,
                           u, r/(16*c)**2, lambda y: y-Q(8, 16))
    for uh in (U, (2, 0, -1, -2), (-2, 1, 3, 0)):
        for v in V:
            target = dot(U, uh)*v/n
            counts[1] += check([16*v*u for u in U], 0, [z/(16*c*root) for z in uh],
                               target, dot(uh, uh)/n/(16*c)**2, lambda y: y*root/n)
    for vh in (V, (-1, 2), (0, -3)):
        for w in W:
            target = dot(V, vh)*w/h
            counts[2] += check([-16*v*w for v in V], 0, [-root*z/(16*c*h) for z in vh],
                               target, r*dot(vh, vh)/h/(16*c)**2, lambda y: -y)
    assert min(counts) > 0
    return dict(conditional_moments=22, wrong_offset_scale_sign=counts)


def coefficients(slopes):
    # Coefficients in the variable i*omega of the product of affine factors.
    a = [Q(1)]
    for z in slopes:
        a.append(Q())
        for j in range(len(a)-1, 0, -1):
            a[j] += a[j-1]*z
    return a


def score():
    tested = bad = 0
    for b, wh in product((-5, 0, 5, Q(11, 2), 6), (W, (2, 0, -1, 2), (1, 1, 1, 1))):
        def expected(offset):
            out = [Q()]*(n+1)
            for x, p in law([-Q(5, 2)+b*w for w in W]):
                a = coefficients(wh[j]*(x[j]+offset)/(c*root) for j in range(n))
                out = [v+p*z for v, z in zip(out, a, strict=True)]
            return out
        target = coefficients(Q(b*W[j]*wh[j], n) for j in range(n))
        assert expected(5*c/(2*root)) == target
        assert target[1] == b*dot(W, wh)/n
        bad += expected(0) != target
        tested += 1
    assert bad > 0
    return dict(products=tested, missing_baseline=bad)


def kernel():
    # Independent Simpson quadrature for the triangular density of omega/J.
    m, bad = 2048, 0
    points = (0, .01, .16, 1, pi, 4.5, 6)
    for z in points:
        def term(i):
            v = 2*i/m
            return (1-v/2)*cos(z*v)
        val = (term(0)+term(m)+fsum((4 if i % 2 else 2)*term(i)
                                    for i in range(1, m)))*2/(3*m)
        sinc = sin(z)/z if z else 1
        assert abs(val-sinc*sinc) < 1e-10
        bad += abs(val-sinc) > 1e-4
    assert bad > 0
    assert 16*pi/32**2 < 1/8 < 16*pi/16**2
    zmax = Q(".1")+Q("6.1")*Q(".01")
    assert (1-zmax**2/6)**2 > Q(1, 2)
    assert 6-Q("1.01")*Q("5.5") > Q(".4") and 1/Q(".4")**2 < 7
    assert Q(".41")+Q(1, 2) == Q(".91")
    assert log(20) < (.95-.91)*10**10 and log(11) < (1-.95)*10**10
    return dict(triangular_integrals=len(points), single_uniform=bad)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    print(json.dumps(dict(decoders=decode(), score=score(), kernel=kernel()), sort_keys=True))
