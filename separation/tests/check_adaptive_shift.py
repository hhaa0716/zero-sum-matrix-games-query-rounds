"""Finite checks for Appendix H.3. Only the Python standard library is used.

The toy channel has one standard normal latent y. First g=z*y+noise is
revealed. Conditional on g>0 the statistician reads x=y+noise. Only when
x>0 does the statistician read w=y+noise. Thus three stopping records have
different posterior means and precisions. Quadrature uses the zero-target
law; the comparison values are independent Gaussian orthant formulae.
These calculations test identities, not the paper's asymptotic theorem.
"""
import cmath
import json
from math import cos, exp, fsum, pi, sqrt


def legendre(x, n):
    p, q = 1.0, x
    for j in range(2, n + 1):
        p, q = q, ((2 * j - 1) * x * q - (j - 1) * p) / j
    return q, n * (p - x * q) / (1.0 - x * x)


def half_normal_quadrature(n=36):
    """Gauss-Legendre nodes and standard Gaussian weights restricted to [0,10]."""
    for j in range(1, n + 1):
        x = cos(pi * (j - 0.25) / (n + 0.5))
        for _ in range(20):
            p, dp = legendre(x, n)
            x -= p / dp
            if abs(p) < 1e-14:
                break
        p, dp = legendre(x, n)
        assert abs(p) < 1e-10
        u = 5 * (x + 1)
        yield u, 10 / ((1 - x*x) * dp*dp) * exp(-u*u/2) / sqrt(2*pi)


def likelihood(z, g, h, j):
    # Here y given the null record has mean h/j and variance 1/j.
    a = j + z*z
    return cmath.sqrt(j/a) * cmath.exp(((h+z*g)**2 / a - h*h/j)/2)


def shifted_bound(z, g, h, j, omit_cross=False):
    # Integrate the absolute shifted envelope analytically under the real posterior.
    b, t = z.real, z.imag
    v = g / j
    lam = j + b*b
    mean_num = h + b*g
    u = mean_num if omit_cross else mean_num + 2*b*t*t*v
    exponent = ((u*u/(lam-t*t)-mean_num*mean_num/lam)
                + t*t*(-2*g*v+lam*v*v))/2
    return exp(exponent)*sqrt(lam/(lam-t*t))


def quadrant(z):
    return 0.25 + cmath.asin(z / cmath.sqrt(2*(1+z*z))) / (2*pi)


def sumc(terms):
    values = list(terms)
    return complex(fsum(x.real for x in values), fsum(x.imag for x in values))


def check():
    half = list(half_normal_quadrature())
    assert abs(fsum(w for _, w in half)-.5) < 1e-12
    full = half + [(-v, w) for v, w in half]
    # Include both a fresh conditional observation and early stopping.
    cases = [-.2+.25j, .4+.31j, .21-.46j, .5, -.5, .13, -.13, .26, -.26]
    crossed = 0
    for z in cases:
        p0 = sumc(wg*likelihood(z, -g, 0, 1) for g, wg in half)
        p1 = sumc(wg*wx*likelihood(z, g, -sqrt(2)*x, 2)
                  for g, wg in half for x, wx in half)
        p2 = sumc(wg*wx*wu*likelihood(z, g, 3*x/sqrt(2)+sqrt(1.5)*u, 3)
                  for g, wg in half for x, wx in half for u, wu in full)
        assert abs(p0-.5) < 2e-10
        assert abs(p1-(.5-quadrant(z))) < 2e-10
        assert abs(p2-quadrant(z)) < 2e-10
        assert abs(p0+p1+p2-1) < 2e-10
        # Ignoring the first observation leaves g independent of the branch
        # selection, which incorrectly predicts 1/4 for the third branch.
        crossed += abs(p2-.25) > 1e-6
    assert crossed == len(cases)

    total = miss_cross = 0
    for z in cases[:3]:
        for g in [-2., -1., -.25, .5, 1.25, 2.]:
            for h in [-3., -1., 0., .25, 1., 3.]:
                for j in (1., 2., 3.):
                    reachable = ((g<0 and h==0 and j==1) or
                                 (g>0 and ((j==2 and h<0) or j==3)))
                    if not reachable:
                        continue
                    ratio = abs(likelihood(z,g,h,j))/likelihood(z.real,g,h,j).real
                    assert ratio <= shifted_bound(z,g,h,j)+1e-11
                    miss_cross += ratio > shifted_bound(z,g,h,j,True)+1e-8
                    total += 1
    assert miss_cross > 0

    # A random scalar disclosure may be used to choose the branch orientation
    # before moment matching. The two priors match orders 0,1,2, not order 3.
    laws = [[(-1., .5), (1., .5)], [(-2., .2), (.5, .8)]]
    for r in range(3):
        assert abs(fsum(w*v**r for v,w in laws[0])
                   - fsum(w*v**r for v,w in laws[1])) < 1e-13
    controls = 0
    for sigma in (-2., -.5, .75, 1.):
        # Use the sign of sigma to choose g>0 or g<0.
        rates = [sumc(w*quadrant(.07*abs(sigma)*v) for v,w in mu)
                 for mu in laws]
        assert 0 < abs(rates[0]-rates[1]) < 1/16
        if sigma < 0:
            wrong = sumc(w*quadrant(.07*sigma*v) for v,w in laws[1])
            controls += abs(rates[1]-wrong) > 1e-9
    assert controls == 2
    return dict(stopped_probabilities=3*len(cases),
                likelihood_normalizations=len(cases),
                reject_ignored_target=crossed,
                envelope_cases=total, reject_omitted_cross=miss_cross,
                disclosure_cases=4, reject_ignored_disclosure=controls)


if __name__ == '__main__':
    print(json.dumps(check(),sort_keys=True))

