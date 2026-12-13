"""Exact rational certificates for the adaptive hidden-location lemma.

The tree exercises escalating probes, switches of blocks, early stops,
and one response depending on all locations in its selected block.
Counterexamples at the end check that specific shortcuts are invalid.
"""
from fractions import Fraction as F
from math import prod
import json

c = F(1, 16)
zr, zi = F(6, 5), F(8, 5)
assert zr*zr + zi*zi == 4
T = 2
params = (F(1, 2), F(-1, 3), F(0))
laws = [tuple((1+u*t)/(2*T) for t in (1, 1, -1, -1)) for u in params]
fs = [tuple(t/(1+u*t) for t in (1, 1, -1, -1)) for u in params]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def potential(b, ll):
    q, f = laws[b], fs[b]
    assert dot(q, f) == 0 and sum(q) == 1
    S = dot(q, ll)
    M = sum(x*y*z for x, y, z in zip(q, f, ll))/S
    A = sum(x*(y-1)**2/(y+1) for x, y in zip(q, ll))
    V = min(F(1), A/S)
    W = 1+2*zr*c*M+64*c*c*V
    absolute_sq = (1+zr*c*M)**2+(zi*c*M)**2
    assert M*M <= 16*V and W >= absolute_sq >= F(9, 16)
    return S, M, A, V, W, absolute_sq


def run():
    initial = [(F(1),)*(2*T)]*len(laws)
    counts = dict(nodes=0, leaves=0, switches=0, early=0, mixed=0, clipped=0)
    gamma = F(1, 8)
    n = 10
    target = F(1, 3)
    et = e0 = ref = zsq = wt = F(0)
    def go(lists, b, loc, depth, path, mass, mass0, masst):
        nonlocal et, e0, ref, zsq, wt
        st = [potential(j, ll) for j, ll in enumerate(lists)]
        assert mass0 == mass*prod(x[0] for x in st)
        assert masst == mass0*prod(1+c*target*x[1] for x in st)
        if depth == n or (depth >= 5 and path % 17 == 2):
            counts['leaves'] += 1
            counts['early'] += int(depth < n)
            ref += mass
            e0 += mass0
            et += masst
            zsq += mass0*prod(x[5] for x in st)
            wt += mass0*prod(x[4] for x in st)
            return
        counts['nodes'] += 1
        if path == 0:
            slopes = (F(1, 3),)*4
            counts['mixed'] += 1
        elif depth % 5 == 3:
            slopes = (F(1, 4), F(-1, 4), F(1, 8), F(-1, 8))
            counts['mixed'] += 1
        else:
            slopes = tuple(F(k == loc, 2) for k in range(2*T))
        G = dot(laws[b], [x*x for x in slopes])
        assert 0 <= G <= gamma
        S, M, A, V, W, _ = st[b]
        counts['clipped'] += int(V == 1)
        nextF = nextM = nextV = nextW = total = F(0)
        for bit in (0, 1):
            sign = 2*bit-1
            ratios = [1+sign*z for z in slopes]
            assert min(ratios) >= F(1, 2)
            new = lists.copy()
            new[b] = tuple(x*y for x, y in zip(lists[b], ratios))
            s, m, a, v, w, _ = potential(b, new[b])
            cond = s/(2*S)
            total += cond
            nextF += a/2
            nextM += cond*m
            nextV += cond*v
            nextW += cond*w
            b1 = b if bit or path == 0 else (b+1+path%2) % len(laws)
            k1 = loc if bit else (loc+depth+1) % (2*T)
            counts['switches'] += int(b1 != b)
            pt = cond*(1+c*target*m)/(1+c*target*M)
            go(new, b1, k1, depth+1, 2*path+bit, mass/2,
               mass0*cond, masst*pt)
        assert total == 1 and nextM == M
        assert nextF <= A+4*G
        assert nextV <= V+12*G
        assert nextW <= W+768*c*c*G
        assert nextW <= W*(1+1400*c*c*gamma)
    go(initial, 0, 0, 0, 0, F(1), F(1), F(1))
    assert ref == e0 == et == 1
    assert 1 <= zsq <= wt <= (1+1400*c*c*gamma)**n
    assert min(counts.values()) > 0
    return counts


def adversarial():
    # Repeated favorable responses can concentrate the posterior far above
    # the original 1/T. The estimate in the lemma covers all paths together.
    T0 = 64
    lr = F(3, 2)**24
    posterior = lr/(lr+T0-1)
    assert posterior > F(99, 100) > F(1, T0)
    # Differential information of a single *posterior* query need not be
    # O(1/T). Prepare a selected slot of posterior probability close to 1/2.
    T1 = 2**18
    lr = F(3, 2)**31
    post = lr/(lr+T1-1)
    assert F(2, 5) < post < F(3, 5)
    assert (post/2)**2 > 1000*F(1, 4*T1)
    # The untruncated F/S does not dominate the capped statistic in size
    # uniformly. F/S tends to infinity when all local likelihoods are small.
    base = (F(1, 2)**16,)*4
    s, _, ff, v, *_ = potential(0, base)
    assert v == 1 and ff/s > 10**4
    # A query affecting one location can inflate the drift of F/S if
    # some likelihoods are of order one while S is tiny.
    t = 2**18
    weights = (F(1, t), F(t-1, t))
    ll = (F(1), F(1, t*t))
    phi = lambda x: (x-1)**2/(x+1)
    f = lambda a: dot(weights, [phi(x) for x in a])
    S = dot(weights, ll)
    delta = sum(f((F(2+j, 2), ll[1])) for j in (-1, 1))/2-f(ll)
    assert delta/S > 1000*F(1, 4*t)
    return dict(posterior_cap_rejected=True, conditional_cost_rejected=True,
                uncapped_drift_rejected=True)


if __name__ == '__main__':
    print(json.dumps(dict(adaptive_tree=run(), controls=adversarial()), sort_keys=True))
