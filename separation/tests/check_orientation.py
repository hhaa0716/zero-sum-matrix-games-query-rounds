"""Exact finite checks of the rank-one orientation test. Standard library only.
They check identities, not concentration as n tends to infinity."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import json


def signs(means):
    for x in product((-1, 1), repeat=len(means)):
        pr = prod((Q(1) + b * z) / 2 for b, z in zip(means, x))
        if pr:
            yield x, pr


def training():
    counts = dict(columns=0, noisy_mean=0, conditional_variance=0, omitted_correction_rejected=0)
    # sqrt(n)=2. The signs within each column are independent conditionally
    # on the row parameters and the latent column vector.
    for h in range(1, 4):
        for tw in product(((-2,1),(-1,-1),(0,1),(1,Q(1,2)),(2,-1)), repeat=h):
            t, w = zip(*tw)
            m = sum(Q(x)*z for x,z in tw) / h
            B = sum(Q(z)**2 for z in w) / h**2
            wt = sum((Q(x)*z)**2 for x,z in tw) / h**2
            for T in ((-1,1,0,1),(-1,Q(1,2),Q(-1,2),-1),(1,1,1,1)):
                a = sum(Q(u)**2 for u in T)/4
                R = Q(0)
                for u in T:
                    data = [(sum(Q(z)*b for z,b in zip(w,x))/h,p)
                            for x,p in signs([Q(y)*u/2 for y in t])]
                    e = sum(X*p for X,p in data)
                    assert e == m*u/2
                    v = sum(p*(X-e)**2 for X,p in data)
                    assert v == B-wt*Q(u)**2/4 and v <= Q(1,h)
                    assert sum(p*(X-e)**4 for X,p in data) <= Q(6,h*h)
                    R += sum(p*X**2 for X,p in data) - B
                    counts["columns"] += 1
                    counts["conditional_variance"] += 1
                assert R == a*(m*m-wt)
                counts["noisy_mean"] += 1
                counts["omitted_correction_rejected"] += int(R != a*m*m)
    assert counts["omitted_correction_rejected"] > 0
    return counts


def test_rows():
    nchecks = bad = 0
    # With two factors the integrated real product is 1-2 z_j z_k X_j X_k/3.
    # Test independence of the filter on coordinates 0,1 and estimator on 2,3.
    for t in (-2,-1,0,1,2):
        for T in ((-1,1,1,-1),(1,0,1,-1),(1,Q(1,2),1,Q(-1,2))):
            means = [Q(t)*u/2 for u in T]
            for z in product((Q(-1,2),Q(1,4),Q(1,2)),repeat=4):
                score = Q(0)
                pilot = Q(0)
                overlap = Q(0)
                for x,p in signs(means):
                    keep = int(abs(z[0]*x[0]+z[1]*x[1])<=Q(1,2))
                    pilot += p*keep
                    score += p*keep*(1-Q(2,3)*z[2]*z[3]*x[2]*x[3])
                    overlap += p*keep*(1-Q(2,3)*z[0]*z[1]*x[0]*x[1])
                assert score == pilot*(1-Q(2,3)*z[2]*z[3]*means[2]*means[3])
                bad += int(overlap != pilot*(1-Q(2,3)*z[0]*z[1]*means[0]*means[1]))
                nchecks += 1
    assert bad > 0
    return dict(split=nchecks, overlaps_rejected=bad)


if __name__ == '__main__':
    print(json.dumps(dict(training=training(), test=test_rows()),sort_keys=True,indent=2))
