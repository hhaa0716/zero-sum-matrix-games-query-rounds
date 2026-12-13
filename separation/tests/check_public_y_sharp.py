"""Public weak certificate test. Finite exact-arithmetic checks in Python 3.11+.
The examples verify the quantitative identities and include negative controls.
They are not a proof of the asymptotic result or a general BSS implementation.
"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement

import json


def check_tails():
    checked=wrong_cut=0
    for v in combinations_with_replacement(range(7),10):
        if not sum(v):
            continue
        b=tuple(F(x,sum(v)) for x in v[::-1])
        ell=[1,2,4,8]
        assert sum(d*b[d] for d in ell)<=2
        for k in ell:
            # Bound sqrt(k sum_tail b_i^2) by sum_{d>=k} sqrt(kd)b_{d+1}.
            # Verify the first inequality before taking square roots.
            assert sum(x*x for x in b[k:])<=sum(d*b[d]**2 for d in ell if d>=k)
            checked+=1
    # Keeping high-weight rows without first retaining the positive row
    # can lose the mean separation, even for a one-column game.
    for den in range(3,25):
        weights=[F(den-1,den),F(1,den)]
        means=[0,F(1,2)]
        assert sum(x*m for x,m in zip(weights,means))>0>=weights[0]*means[0]
        wrong_cut+=1
    return dict(tail_checks=checked,reject_omitted_positive=wrong_cut)


def check_middle():
    # Nonpositive means, including ties. The two-row vertices are obtained by
    # transporting the deficits to equal surpluses.
    rows=((-1,-1,-1),(-1,-1,0),(-1,0,0),(0,-1,0),(-1,0,1))
    means=[F(sum(row),3) for row in rows]
    def blend(p):
        return tuple(sum(w*r[j] for w,r in zip(p,rows)) for j in range(3))
    cases=pairs=ordinary=0
    for raw in product(range(3),repeat=len(rows)):
        if not sum(raw):
            continue
        p=[F(x,sum(raw)) for x in raw]
        target=blend(p)
        mu=sum(target)/3
        deficit=sum(w*(mu-m) for w,m in zip(p,means) if m<mu)
        mix=[]
        for i,(u,a) in enumerate(zip(p,means)):
            if not u:
                continue
            ordinary+=a!=mu
            if a==mu:
                mix.append((u,tuple(F(i==h) for h in range(len(rows)))))
            if a<mu:
                for j,(v,b) in enumerate(zip(p,means)):
                    if b>mu and v:
                        mass=u*v*(b-a)/deficit
                        x=(b-mu)/(b-a)
                        mix.append((mass,tuple(x*(i==h)+(1-x)*(j==h) for h in range(len(rows)))))
        assert sum(z for z,_ in mix)==1
        assert all(sum(z*q[i] for z,q in mix)==p[i] for i in range(len(rows)))
        for z,q in mix:
            assert sum(t>0 for t in q)<=2
            assert sum(blend(q))/3==mu
        error=F(0)
        for (z,q),(w,r) in product(mix, repeat=2):
            h=blend([(x+y)/2 for x,y in zip(q,r)])
            assert sum(h)/3==mu
            error+=z*w*sum((x-y)**2 for x,y in zip(h,target))/3
            pairs+=1
        assert error<=F(1,2)
        cases+=1
    assert ordinary>0
    windows=0
    for d in range(1,12):
        M=2**d
        for i in range(1,512):
            assert sum(k<i<=M*k for k in (2**h for h in range(10)))<=d
            windows+=1
    return dict(extreme_mixtures=cases,pairs=pairs,windows=windows,
                individual_rows_may_change_mean=ordinary)


def check_sampling():
    count=0
    n=4
    for xraw in product(range(3), repeat=n):
        if not sum(xraw):
            continue
        x=[F(a,sum(xraw)) for a in xraw]
        for b in product((-1,1),repeat=n):
            for k in (1,2):
                tail=sorted(range(n),key=lambda i:-x[i])[k:]
                v=[n*x[i]*b[i] if i in tail else F(0) for i in range(n)]
                W=sum(v)/n
                E2=sum(z*z for z in v)/n
                # Two independent uniform whole-row samples.
                values=[(a+c)/2 for a,c in product(v, repeat=2)]
                assert sum(values)/len(values)==W
                err=sum((z-W)**2 for z in values)/len(values)
                assert err==(E2-W**2)/2<=F(n,2)*sum(x[i]**2 for i in tail)
                count+=1
    return count


def check_design():
    # Uniform six-column example with U=span{1,z}. Select a center and
    # one signed endpoint. Each gets weight 2. Other weights vanish.
    z=(-1,-1,0,0,1,1)
    designs=list(product((2,3),(0,1,4,5)))
    for i in range(6):
        assert F(sum(2*(i in d) for d in designs),len(designs))<=F(9,6)
    # Weighted Gram in {1,z} is [[4,2e],[2e,2]],
    # while the population Gram is diag(1,2/3).
    for e in (-1,1):
        assert 3*(2-F(2,3))-(2*e)**2>=0
        assert 5*(6-2)-(2*e)**2>=0
    checked=clipped=0
    for R in product((-1,0,1),repeat=6):
        a=F(sum(R),6)
        b=F(sum(t*r for t,r in zip(z,R)),4)
        target=sum((r-a-b*t)**2 for r,t in zip(R,z))/6
        Eerr=F(0)
        for i,j in designs:
            p=R[i]
            q=(R[j]-p)*z[j]
            assert p+q*z[j]==R[j]
            pred=[p+q*t for t in z]
            clip=[max(-1,min(1,u)) for u in pred]
            clipped+=any(abs(u)>1 for u in pred)
            err=sum((r-u)**2 for r,u in zip(R,clip))
            raw=sum((r-u)**2 for r,u in zip(R,pred))
            assert err<=raw
            Eerr+=F(err,6*len(designs))
            checked+=1
        assert Eerr<=74*target
    # If we always use the same two labels, their weight can dominate
    # the original mass by an arbitrary factor. One outlier then breaks
    # the claimed constant-factor bound.
    n=200
    assert n-1>74
    return dict(fits=checked,clipping_needed=clipped)


def check_variance_gate():
    # Under a weak row with mean 0 take residuals +/-1/2 equally likely.
    # T=2^15 P0/s^2. Without the variance gate a corrected estimate
    # exceeds s/2 with probability at least 1/2-(Ts+1)*sqrt(2/T),
    # by symmetry and the central binomial upper bound.
    cases=0
    for p in range(256,513,8):
        s=F(1,2**p)
        P0=F(1,2**(p//8))
        T=2**15*P0/s**2
        assert T.denominator==1
        assert (T*s+1)**2*2/T<F(1,16)
        assert F(1,4)>16*P0
        cases+=1
    assert F(128,2**15)<F(1,8)
    assert F(1,16)+F(16,2**15)<F(1,8)
    assert F(16,32*2**15)<F(1,8)
    assert F(74*10**5,10**9)<F(1,100)
    return dict(reject_missing_variance_gate=cases)


if __name__=='__main__':
    print(json.dumps(dict(tails=check_tails(),middle=check_middle(),sampler=check_sampling(),
        regression=check_design(),validation=check_variance_gate()),sort_keys=True))
