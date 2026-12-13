"""Exact finite checks for the localized comparison of lower-tail gains.

a, z, eta are integers in the same arbitrary units.  For alpha=k/l and
integer masses w summing to M, every score is stored multiplied by M*k.
The tests cover all real threshold pairs via the piecewise-affine vertices,
not a numerical grid.  The comparison cases use rational atom masses.
No external dependencies.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import lcm
from random import Random
import json


def vertices(a, b, shifts):
    # For a strip between two shifts, intersect every vertical/horizontal
    # kink line with both boundaries and with the other family of kink lines.
    # In the unbounded end cells the difference is constant along (1,1).
    lo, hi = min(shifts), max(shifts)
    points = {(t, u) for t in b for u in a if lo <= t-u <= hi}
    for d in shifts:
        points.update((t, t-d) for t in b)
        points.update((u+d, u) for u in a)
    return sorted(points)


def score_table(x, support, w, k, l):
    m = sum(w)
    return {t: m*k*t - l*sum(c*max(0, t-y) for c, y in zip(w, support))
            for t in x}


def maximizers(tab, support):
    # Include interior points of every nontrivial maximizing interval.
    best = max(tab[t] for t in support)
    lo = min(t for t in support if tab[t] == best)
    hi = max(t for t in support if tab[t] == best)
    assert (lo+hi) % 2 == 0
    mid = (lo+hi)//2
    assert tab[mid] == best
    return best, sorted({lo, mid, hi})


def family(a, z, eta, laws, k, l, counts):
    assert len(a) == len(z) and all(0 <= x <= eta for x in z)
    assert 0 < k < l and len(set(map(sum, laws))) == 1
    assert all(len(w) == len(a) and min(w) >= 0 and sum(w) > 0 for w in laws)
    # Doubling the common unit permits exact midpoint witnesses.
    a = tuple(2*x for x in a)
    b = tuple(x+2*y for x, y in zip(a, z))
    eta *= 2
    vu = vertices(a, b, (0, eta))
    U = {(x+y)//2 for x in a for y in a}
    T = {(x+y)//2 for x in b for y in b}
    T |= U | {u+eta for u in U}
    T |= {t for t, _ in vu} | set(a) | set(b) | {u+eta for u in a}
    U |= T | {t-eta for t in T} | {u for _, u in vu}
    data = []
    for w in laws:
        f = score_table(T, b, w, k, l)
        g = score_table(U, a, w, k, l)
        mz, d = maximizers(f, b)
        m0, e = maximizers(g, a)
        counts['plateau_laws'] += int(len(d) > 1 or len(e) > 1)
        # Both differences are affine between the listed kinks, and constant
        # outside their extreme kinks. These comparisons test every piece.
        diag = [f[t]-g[t] for t in sorted(T)]
        edge = [f[t]-g[t-eta] for t in sorted(T)]
        assert diag == sorted(diag) and edge == sorted(edge, reverse=True)
        data.append((f, g, mz-m0, d, e, [f[t]-g[u] for t, u in vu]))

    for f, g, gp, dz, _, pv in data:
        for h, r, gq, _, e0, qv in data:
            counts['ordered_pairs'] += 1
            sup = max(x-y for x, y in zip(pv, qv))
            assert gp-gq <= sup
            for t, u in product(dz, e0):
                v = max(u, min(t, u+eta))
                assert u <= v <= u+eta
                if t < u:
                    counts['clip_low'] += 1
                    assert gp <= f[t]-g[t] <= f[v]-g[u]
                elif t > u+eta:
                    counts['clip_high'] += 1
                    assert gp <= f[t]-g[t-eta] <= f[v]-g[u]
                else:
                    counts['inside'] += 1
                    assert gp <= f[v]-g[u]
                assert gq >= h[v]-r[u]
                assert gp-gq <= f[v]-g[u]-h[v]+r[u] <= sup


def negative_controls():
    # alpha=1/2 and weights divided by 4.  All examples use eta=2 in
    # integer units, so dividing a,z,eta by 4 also puts them in [0,1]
    # except for the deliberately negative perturbation.
    examples = [
        ('strip_edges_only', (0, 2, 2, 0), (0, 2, 0, 2), (1, 0, 2, 1), ((0,), (2,))),
        ('half_width',       (0, 2, 0), (0, 3, 1), (2, 2, 0), ((0, 1),)),
        ('negative_shift', (-1, 0, -2), (2, 0, 2), (0, 1, 3), ((0, 2),)),
        ('oversized_shift',  (0, 3, 0), (0, 3, 1), (2, 2, 0), ((0, 2),)),
    ]
    controls = {}
    for name, z, p, q, regions in examples:
        a = (0, 0, 1, 2)[:len(z)]
        b = tuple(x+y for x, y in zip(a, z))
        pts = [point for region in regions for point in vertices(a, b, region)]
        T = {t for t, _ in pts} | set(b)
        U = {u for _, u in pts} | set(a)
        f, h = [score_table(T, b, w, 1, 2) for w in (p, q)]
        g, r = [score_table(U, a, w, 1, 2) for w in (p, q)]
        lhs = max(f.values())-max(g.values())-max(h.values())+max(r.values())
        rhs = max(f[t]-g[u]-h[t]+r[u] for t, u in pts)
        assert lhs > rhs
        controls[name] = dict(lhs=str(F(lhs, 4)), restricted_rhs=str(F(rhs, 4)))
    return controls


def run():
    counts = dict(ordered_pairs=0, plateau_laws=0, clip_low=0, clip_high=0, inside=0)
    laws = [w for w in product(range(5), repeat=3) if sum(w) == 4]
    for a in combinations_with_replacement((0, 1, 3, 6), 3):
        for z in product(range(3), repeat=3):
            for k in (1, 2, 3):
                family(a, z, 2, laws, k, 4, counts)
    assert counts['ordered_pairs'] == 364500
    rng = Random(621133)
    for i in range(300):
        n = rng.randrange(2, 10)
        eta = rng.randrange(0, 12)
        a = tuple(rng.choice((-1000, -1, 0, 0, 2, 13, 5000)) for _ in range(n))
        z = tuple(rng.randrange(eta+1) for _ in a)
        p, q = [tuple([rng.randrange(1, 30)] +
                      [rng.randrange(30) for _ in range(n-1)]) for _ in range(2)]
        m = lcm(sum(p), sum(q))
        laws2 = [tuple(x*(m//sum(w)) for x in w) for w in (p, q)]
        k, l = rng.choice(((1, 1009), (1008, 1009), (11, 73), (1, 2),
                           (eta, eta+1) if eta else (1, 3)))
        family(a, z, eta, laws2, k, l, counts)
    assert min(counts.values()) > 0
    print(json.dumps(dict(exact=counts, counterexamples=negative_controls()), sort_keys=True))


if __name__ == '__main__':
    run()
