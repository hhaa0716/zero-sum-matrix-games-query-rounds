"""Finite checks of the entropy and drift steps for the one-sided support bound.
Uses exact binomial formulas with short samples to test the entropy inequality
with its actual false-positive correction. Checks the stated dyadic constants
separately. Pure-label drift checks use the full sample sizes of the theorem.
"""
from itertools import product
from math import ceil, comb, exp, fsum, log
import json

c0 = 1-exp(-1)
counts = {}
def add(key):
    counts[key] = counts.get(key,0)+1

def members(s):
    return tuple(i for i in range(3) if (s >> i) & 1)

def ent(p):
    return -fsum(u*log(u) for u in p if u>0)

def kernel(m,x):
    return tuple(comb(m,i)*x**i*(1-x)**(m-i) for i in range(m+1))

scales = ((1/16,8),(1/8,4),(1/4,2),(1/2,1))
kernel0 = {m:[kernel(m,j/2) for j in range(3)] for _,m in scales}
def mixture(mu):
    return {m:tuple(fsum(mu[j]*h[j] for j in range(3))
                    for h in zip(*kernel0[m])) for _,m in scales}
def maximize(s):
    # By reflection symmetry, the only three-candidate case has an
    # optimizer of the form (t/2,1-t,t/2). All other cases are segments.
    if s == 0:
        return 0,{}
    i,j = min(members(s)),max(members(s))
    a = mixture((.5,0,.5) if s==7 else [int(h==i) for h in range(3)])
    b = mixture([int(h==(1 if s==7 else j)) for h in range(3)])
    def combine(t):
        return {m:tuple(t*u+(1-t)*v for u,v in zip(a[m],b[m])) for _,m in scales}
    lo,hi = 0.,1.
    for _ in range(50):
        t = (lo+hi)/2
        z = combine(t)
        deriv = -fsum(l*(u-v)*log(w) for l,m in scales
                      for u,v,w in zip(a[m],b[m],z[m]) if w>0)
        if deriv>0: lo=t
        else: hi=t
    z = combine((lo+hi)/2)
    value = fsum(l*ent(z[m]) for l,m in scales)
    for j in members(s):
        # The entropy tangent plane is a global upper bound.
        cross = -fsum(l*v*log(w) for l,m in scales
                     for v,w in zip(kernel0[m][j],z[m]) if v>0)
        assert cross <= value + 1e-10
        add('entropy_tangents')
    return 2+value,z

opts = [maximize(s) for s in range(8)]
for s in range(1,8):
    f,p = opts[s]
    for a,b,tau in product(range(5),range(5),range(1,5)):
        t = sum(1<<j for j in members(s) if a*(2-j)+b*j>=2*tau)
        fnew,q = opts[t]
        def bad(z):
            return fsum(l*w for l,m in scales for i,w in enumerate(z[m])
                        if a*(m-i)+b*i<(tau-4*l)*m)
        err = bad(q) if t else 0
        drop = f-fnew
        assert drop >= c0*bad(p)-err-1e-10
        add('column_transitions')
        if drop < c0*bad(p)-1e-9:
            add('reject_missing_false_positive')
        if not t:
            add('empty_set')
            continue
        kl = fsum(l*u*log(u/v) for l,m in scales
                  for u,v in zip(q[m],p[m]) if u>0)
        assert drop >= kl-1e-10
        add('entropy_kl')
        if any(u==0 and v>0 for l,m in scales for u,v in zip(q[m],p[m])):
            add('reject_reversed_kl')

# Bound the two Hoeffding tails including the rounded tail sample count.
for d in (1,1/4,1/8,1/64,1/1024,1/2**24):
    lam=d/8
    loss=0
    while lam<=1:
        loss+=2**-20*d*d/lam
        for alpha in (0,2**-16,1/8,1/3,1/2,1):
            m=ceil(64*log(2+lam/d)/lam**2)
            r=max(1,ceil(64*alpha**2*log(2+lam/d)/lam**2))
            pr=2*exp(-m*lam**2/2)
            if alpha>0: pr+=2*exp(-r*lam**2/(2*alpha**2))
            assert pr<=2**-20*(d/lam)**2
            add('sampling_tails')
        lam*=2
    assert loss<=2**-16*d

# Exact label laws for candidates with p=q a pure row. A reduced candidate
# set suffices for the local drift proof. Eagerly retiring columns without
# revealing them violates the invariant that every survivor passes them.
d,tau,k=1/8,3/4,2
ls = tuple(2**i*d/8 for i in range(7))
q = sum(l for l in ls if l<tau)
a = 1/k
kappa = k**.5+sum(l*(k+1) for l in ls)
def F(s):
    return 2+sum(ls)*log(len(members(s))) if s else 0
for rows in product(range(8),repeat=3):
    # Bit j of rows[i] denotes a one payoff.
    cols = tuple(sum(1<<i for i,r in enumerate(rows) if (r>>j)&1) for j in range(3))
    for ymask in range(1,8):
        y = members(ymask)
        if any((r&ymask).bit_count() > (tau-d)*len(y) for r in rows):
            continue
        for active in range(1,8):
            js=members(active)
            for s in range(1,8):
                xs=members(s)
                if any((r|active)!=7 for i,r in enumerate(rows) if i in xs):
                    continue
                w=1/3
                psi=F(s)+kappa*sum(log(2*a/w) for j in y if j in js)/len(y)
                col=fsum(w/2*(F(s&cols[j])-F(s)) for j in js)
                R=fsum(w*q*(1-len(members(s&cols[j]))/len(xs)) for j in js)
                row=0
                for i in xs:
                    bad=[j for j in js if not ((rows[i]>>j)&1)]
                    b=w*len(bad)
                    new={j:w*(1+(j in bad))/(1+b) for j in js}
                    assert sum(new.values())<=1+1e-12
                    retire=[j for j in js if new[j]>=a]
                    assert a*len(retire)<=len(js)*w+b-sum(
                           new[j] for j in js if j not in retire)+1e-12
                    t=s
                    for j in retire:
                        t &= cols[j]
                    if t!=s: add('reject_unrevealed_retirements')
                    post=F(t)+kappa*sum(log(2*a/new[j]) for j in y if j in js
                                     and j not in retire)/len(y)
                    row+=q/(16*kappa*len(xs))*(post-psi)
                assert row+col<=-R/8-d/512+1e-10
                add('low_drift')
                if row>-R/8-d/512+1e-9:
                    add('reject_missing_column_step')
for name in ('sampling_tails','entropy_kl','column_transitions','empty_set',
             'low_drift','reject_unrevealed_retirements','reject_reversed_kl',
             'reject_missing_false_positive','reject_missing_column_step'):
    assert counts.get(name,0)>0,name
print(json.dumps(counts,sort_keys=True))

