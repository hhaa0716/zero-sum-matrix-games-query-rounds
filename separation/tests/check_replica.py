"""Finite checks for the nested Gaussian construction. Python 3.11+, stdlib.

Covariance calculations use exact fractions. Likelihood checks use small
parameters, floating-point exponentials and an explicit error tolerance.
No sampling. These checks do not certify asymptotics or general adaptivity.
"""
from fractions import Fraction as Q
from itertools import product
from math import cosh, erf, exp, factorial, fsum, log1p, prod, sqrt
import json


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def check_near(a, b):
    assert abs(a-b) <= 2e-12 * max(1, abs(a), abs(b)), (a, b)


def solve_gaussian(cov, rhs):
    """Independent determinant and linear solve by elimination on an SPD matrix."""
    rows = [list(row)+[b] for row, b in zip(cov, rhs, strict=True)]
    det = Q(1)
    for i in range(len(rows)):
        pivot = rows[i][i]
        assert pivot > 0
        det *= pivot
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(len(rows)):
            if i != j:
                m = rows[j][i]
                rows[j] = [x-m*y for x, y in zip(rows[j], rows[i])]
    return det, [row[-1] for row in rows]


def covariance(z):
    return [[Q(i == j)+a*b for j, b in enumerate(z)] for i, a in enumerate(z)]


def conditional_columns():
    cases = changed = 0
    # Each loading already includes C/sqrt(n). The final coordinate is held out.
    for size in range(4):
        for z in product((Q(-1, 3), Q(0), Q(2, 3)), repeat=size):
            h = dot(z, z)
            cov = covariance(z)
            det, inv_z = solve_gaussian(cov, z)
            assert det == 1+h and dot(z, inv_z) == h/(1+h)
            for y in product((Q(-1), Q(1, 2)), repeat=size):
                _, inv_y = solve_gaussian(cov, y)
                m = dot(z, y)/(1+h)
                assert dot(z, inv_y) == m
                assert dot(y, inv_y) == dot(y, y)-dot(z, y)**2/(1+h)
                for t in (Q(-1, 2), Q(0), Q(3, 4)):
                    mean = t*dot(z, inv_y)
                    var = 1+t*t-t*t*dot(z, inv_z)
                    assert mean == t*m and var == 1+t*t/(1+h)
                    # Compare the augmented likelihood with its conditional factorization.
                    y1 = y+(Q(2, 5),)
                    det1, inv_y1 = solve_gaussian(covariance(z+(t,)), y1)
                    assert det1 == det*var
                    assert dot(y1, inv_y1) == dot(y, inv_y)+(y1[-1]-mean)**2/var
                    u = float(var-1)
                    assert (u-log1p(u))/2 <= u*u/4+1e-15
                    changed += int(var != 1)
                    cases += 1
    assert changed
    return dict(exact_schur_cases=cases, omitted_variance_changes=changed)


signs = tuple(product((-1, 1), repeat=3))
row_signs = tuple(product((-1, 1), repeat=2))
masks = tuple(product((0, 1), repeat=3))


def replica_cross_moment():
    """Direct Gaussian inner products vs sign overlaps and determinant bound."""
    cases = wrong = 0
    for mask in product(masks, repeat=2):
        # Two other rows, three columns. D already includes the square of the shift.
        d = [[scale**2 * bit for bit in row]
             for scale, row in zip((0.25, 0.3125), mask)]
        aa, ab, bb = dot(d[0], d[0]), dot(d[0], d[1]), dot(d[1], d[1])
        assert aa+bb <= 1/16
        det = (1-4*aa)*(1-4*bb)-16*ab**2
        bilinear = gaussian = 0.
        for w in signs:
            dw = [dot(row, w) for row in d]
            bilinear += fsum(exp(2*dot(e, dw)) for e in row_signs)/32
            gaussian += exp(2*dot(dw, dw))/8
        assert bilinear <= gaussian+1e-12 <= 1/sqrt(det)+2e-12 <= 2+3e-12
        mu = {(v, r): [scale*r[i]*v[j]*mask[i][j]
                        for i, scale in enumerate((0.25, 0.3125)) for j in range(3)]
              for v in signs for r in row_signs}
        for v, u in product(signs, repeat=2):
            w = [a*b for a, b in zip(v, u)]
            # Independent copies of the row signs in the product of densities.
            actual = fsum(exp(dot(mu[v, r], mu[u, s]))
                          for r, s in product(row_signs, repeat=2))/16
            folded = prod(cosh(dot(row, w)) for row in d)
            check_near(actual, folded)
            shared = fsum(exp(dot(mu[v, r], mu[u, r])) for r in row_signs)/4
            wrong += int(abs(shared-actual) > 1e-7)
            cases += 1
    assert wrong
    return dict(masks=len(masks)**2, integrated_cases=cases,
                incorrectly_shared_row_signs=wrong)


def posterior_overlap():
    """Check the Bayes denominator and row replacement for correlated posteriors."""
    cases = bad_denom = bad_independence = truncations = 0
    # Two symmetric shift distributions agree through order 3.
    left = {-.5: .5, .5: .5}
    right = {-1.: .125, 0.: .75, 1.: .125}
    delta = {b: left.get(b, 0.)-right.get(b, 0.) for b in left.keys() | right.keys()}
    moment = [fsum(p*b**j for b, p in delta.items()) for j in range(39)]
    assert all(x == 0 for x in moment[:4]) and moment[4] != 0
    # Direct integral of the two shifted likelihoods against standard normals.
    direct = {s: fsum(p*q*exp(s*b*c/4) for b, p in delta.items()
                     for c, q in delta.items()) for s in range(-3, 4)}
    series = {s: fsum(moment[j]**2*(s/4)**j/factorial(j)
                     for j in range(4, len(moment))) for s in direct}
    for s in direct:
        check_near(direct[s], series[s])
    for strength in (0.25, 0.625):
        for y in product((-1., 0.5), repeat=3):
            # First channel: exact Gaussian marginal after integrating a row loading.
            weights = {}
            for v in signs:
                z = tuple(strength*(a+1)/2 for a in v)
                h = dot(z, z)
                weights[v] = exp(dot(y, z)**2/(2*(1+h)))/sqrt(1+h)
            norm = fsum(weights.values())
            prior = {v: w/norm for v, w in weights.items()}
            for cap in (1.2, 2.):
                keep = {v: p for v, p in prior.items() if 8*p <= cap}
                mass = fsum(keep.values())
                if mass < .5:
                    continue
                truncations += int(mass < 1-1e-10)
                nu = {v: p/mass for v, p in keep.items()}
                assert max(nu.values())*8 <= 2*cap
                # One other row, whose latent sign is integrated out.
                f = {v: exp(-1.5*strength**2)*cosh(strength*dot(v, y)) for v in nu}
                mix = fsum(nu[v]*f[v] for v in nu)
                post = {v: nu[v]*f[v]/mix for v in nu}
                marg = [fsum(q for v, q in post.items() if v[j] == 1) for j in range(3)]
                indep = {v: prod(p if a == 1 else 1-p for a, p in zip(v, marg))
                         for v in signs}
                for mask in masks:
                    def overlap(v, u):
                        return sum(a*b*m for a, b, m in zip(v, u, mask))
                    event = [(v, u) for v, u in product(post, repeat=2)
                             if abs(overlap(v, u)) > 1]
                    weighted = mix * fsum(post[v]*post[u] for v, u in event)
                    numerator = fsum(nu[v]*nu[u]*f[v]*f[u] for v, u in event)
                    check_near(weighted, numerator/mix)
                    bad_denom += int(abs(weighted-numerator) > 1e-7)
                    def score(dist, kernel):
                        return fsum(dist[v]*dist[u]*kernel[overlap(v, u)]
                                    for v, u in product(dist, repeat=2))
                    integrated = score(post, direct)
                    check_near(integrated, score(post, series))
                    bad_independence += int(abs(integrated-score(indep, direct)) > 1e-9)
                    cases += 1
    assert truncations and bad_denom and bad_independence
    return dict(posterior_cases=cases, nontrivial_truncations=truncations,
                omitted_denominator=bad_denom, marginal_product_errors=bad_independence)


def adaptive_negative_control():
    """A fixed-set Gaussian identity cannot be conditioned on the chosen set."""
    # Read both cells only when the first observation is positive. The true
    # integrated likelihood product on that event uses a shifted Gaussian tail.
    # Replacing it by its noise selection probability would silently lose a term.
    def phi(z):
        return (1+erf(z/sqrt(2)))/2
    cases = wrong = 0
    for a, b, c, d in product((-.75, -.25, .25, .75), repeat=4):
        full = exp(a*c+b*d)
        selected = full*phi(a+c)
        other = full*phi(-a-c)
        check_near(selected+other, full)
        wrong += int(abs(selected-.5*full) > 1e-6)
        cases += 1
    assert wrong == 192
    # An additional check with BOTH latent row signs integrated out.
    # Select the second address only for |Y_1|>1. The selection probability
    # depends on the sum of the two shifts even after averaging their signs.
    def tail(z):
        return phi(z-1)+phi(-z-1)
    avg = fsum(exp((r*s)/2)*tail((r+s)/2) for r, s in row_signs)/4
    assert abs(avg-cosh(.5)*tail(0.)) > .01
    return dict(branches=cases, invalid_fixed_set_factorizations=wrong,
                symmetric_selection_counterexample=True)


if __name__ == '__main__':
    print(json.dumps(dict(columns=conditional_columns(), replicas=replica_cross_moment(),
                          posterior=posterior_overlap(), adaptive=adaptive_negative_control()),
                     sort_keys=True, indent=2))
