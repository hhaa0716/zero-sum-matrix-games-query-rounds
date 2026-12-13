"""Exact checks for empirical tail correction and integration along a segment.

The score vectors may have ties.  The empirical law may lose any atom.
All rare-event and multinomial averages below are rational, without a
Monte Carlo step.  The seeded cases vary the data, not the integration.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, lcm, prod
from random import Random
import json


def parts(n, total):
    if n == 1:
        yield (total,)
        return
    for x in range(total+1):
        for rest in parts(n-1, total-x):
            yield (x,) + rest


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def fill(cost, cap, amount):
    out = [0]*len(cap)
    for i in sorted(range(len(cap)), key=cost.__getitem__):
        out[i] = min(cap[i], amount)
        amount -= out[i]
    assert amount == 0
    return tuple(out)


def correct(cost, cap, raw, target):
    # cap = P' in common units, raw = theta P'.  target = alpha.
    out = list(raw)
    delta = target-sum(raw)
    for i in sorted(range(len(cap)), key=cost.__getitem__, reverse=(delta < 0)):
        v = max(-out[i], min(delta, cap[i]-out[i]))
        out[i] += v
        delta -= v
    assert delta == 0 and sum(out) == target
    assert all(0 <= y <= x for x, y in zip(cap, out))
    assert sum(abs(y-x) for y, x in zip(out, raw)) == abs(sum(raw)-target)
    assert dot(cost, out) == dot(cost, fill(cost, cap, target))
    return out


def correction_cases():
    # Population masses p_i/6, alpha=k/6.  Each y_i is a selected mass
    # in units 1/6, including every grid split of an atom at a tie.
    m, h = 6, 4
    den = lcm(*range(1, m+1))
    stats = dict(corrections=0, added=0, removed=0, unchanged=0, zero_mass=0,
                 ties=0, moments=0, rescale_cap_failures=0,
                 wrong_direction_failures=0)
    for p in parts(3, m):
        laws = []
        for v in parts(3, h):
            w = factorial(h)//prod(factorial(x) for x in v)
            w *= prod(x**s for x, s in zip(p, v))
            if w:
                laws.append((tuple(x*den for x in v), w))
        assert sum(w for _, w in laws) == m**h
        for k in (1, 2, 3, 5):
            target = k*h*den//m
            for c in ((0, 0, 0), (0, 1, 1), (1, 1, 0), (0, 7, 20), (2, 0, 1)):
                opt = dot(c, fill(c, p, k))
                for y in parts(3, k):
                    if any(u>x for u, x in zip(y, p)) or dot(c, y) != opt:
                        continue
                    theta = [den*u//x if x else 0 for x, u in zip(p, y)]
                    assert all(t*x == den*u for t, x, u in zip(theta, p, y))
                    assert all(0 <= t <= den for t in theta)
                    if sum(0 < u < x for u, x in zip(y, p)) >= 2:
                        stats['ties'] += 1
                    first = second = proj = proj2 = abs_corr = 0
                    z = (1, 0, 1)
                    for cap, w in laws:
                        raw = [x*t//den for x, t in zip(cap, theta)]
                        mass = sum(raw)
                        patch = correct(c, cap, raw, target)
                        stats['corrections'] += 1
                        stats['zero_mass'] += int(mass == 0)
                        stats['added' if mass < target else
                              'removed' if mass > target else 'unchanged'] += 1
                        # Uniform rescaling may break a cap when mass is too small.
                        if mass and any(r*target > x*mass for r, x in zip(raw, cap)):
                            stats['rescale_cap_failures'] += 1
                        if mass > target:
                            wrong = fill(c, raw, mass-target)  # discards cheapest
                            if dot(c, raw)-dot(c, wrong) > dot(c, patch):
                                stats['wrong_direction_failures'] += 1
                        first += w*(mass-target)
                        second += w*(mass-target)**2
                        e = k*dot(z, raw)-target*dot(z, y)
                        proj += w*e
                        proj2 += w*e*e
                        abs_corr += w*abs(k*dot(z, patch)-target*dot(z, y))
                    # Before correction both empirical sums are unbiased, with
                    # Var(mean(theta f)) <= alpha/h for any f in [0,1].
                    assert first == proj == 0
                    assert second*m*h <= m**h*k*(h*den)**2
                    assert proj2*m*h <= m**h*k**3*(h*den)**2
                    # E |(p' - p*) f| <= 2/sqrt(alpha h) after correction.
                    assert abs_corr**2*k*h <= 4*m*(m**h*k*target)**2
                    stats['moments'] += 1
    assert min(stats.values()) > 0
    return stats


def path_cases():
    rng = Random(10916)
    stats = dict(paths=0, segments=0, ties=0, crossings=0, zero_support=0,
                 endpoint_rule_failures=0, double_integral_checks=0)
    for case in range(800):
        n, m = rng.randrange(2, 7), 12
        alpha_mass = rng.choice((1, 2, 4, 6, 9, 11))
        # p is strictly positive. v is a possible empirical law on p's support.
        p = [1]*n
        v = [0]*n
        for _ in range(m-n):
            p[rng.randrange(n)] += 1
        for _ in range(m):
            v[rng.randrange(n)] += 1
        a = [rng.choice((0, 0, 1, 2, 9)) for _ in p]
        z = [rng.choice((0, 0, 2, 4, 7)) for _ in p]
        if case % 3 == 1:
            z = [-x for x in z]
        elif case % 3 == 2:
            z = [x-3 for x in z]
        stats['zero_support'] += int(0 in v)
        knots = {F(0), F(1)}
        for i, j in combinations(range(n), 2):
            if z[i] != z[j]:
                t = F(a[j]-a[i], z[i]-z[j])
                if 0 < t < 1:
                    knots.add(t)
        ts = sorted(knots)
        stats['crossings'] += len(ts)-2
        ip = iv = bound = F(0)
        k = alpha_mass
        for lo, hi in zip(ts, ts[1:]):
            mid = (lo+hi)/2
            c = [x+mid*y for x, y in zip(a, z)]
            yp = fill(c, p, k)
            raw = [F(s*y, x) for s, y, x in zip(v, yp, p)]
            yv = correct(c, v, raw, k)
            if len(set(c)) < n:
                stats['ties'] += 1
            for law, y in ((p, yp), (v, yv)):
                # Opposite tie splitting gives the same slope on the open cell.
                rev = fill(c[::-1], law[::-1], k)[::-1]
                assert dot(z, rev) == dot(z, y)
                for t in (lo, hi):
                    costs = [x+t*b for x, b in zip(a, z)]
                    assert dot(costs, y) == dot(costs, fill(costs, law, k))
            ip += (hi-lo)*dot(z, yp)
            iv += (hi-lo)*dot(z, yv)
            bound += (hi-lo)*abs(dot(z, yp)-dot(z, yv))
            stats['segments'] += 1
        b = [x+y for x, y in zip(a, z)]
        for law, integral in ((p, ip), (v, iv)):
            start, stop = fill(a, law, k), fill(b, law, k)
            gain = dot(b, stop)-dot(a, start)
            assert gain == integral
            stats['endpoint_rule_failures'] += int(gain != dot(z, start))
            stats['paths'] += 1
        assert abs(ip-iv) <= bound
        stats['double_integral_checks'] += 1
    assert min(stats.values()) > 0
    return stats


if __name__ == '__main__':
    print(json.dumps(dict(correction=correction_cases(), integration=path_cases()),
                     sort_keys=True))
