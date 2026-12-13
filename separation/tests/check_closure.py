"""Finite diagnostics for the projection closure in P.3 and the pure-row test in Q."""
from fractions import Fraction as F
from math import comb,ceil
from random import Random
import json

def greedy():
    rng=Random(220741)
    # Every row but the last one is Walsh. In the normalized Gram
    # the minimum eigenvalue is 1 minus the length of the cross vector.
    m=512
    eligible=activated=0
    for t in (16,24,32,48,64):
        for turn in range(18):
            support=rng.sample(range(m),t)
            H=[[(-1)**((j&i).bit_count()) for j in range(m)] for i in support]
            z=[sum(c) for c in zip(*H)]
            v=[1]+[(-1 if a>0 else 1) if a and rng.randrange(100)<40 else rng.choice((-1,1)) for a in z[1:]]
            dots=[sum(a*b for a,b in zip(v,h)) for h in H]
            cross=sum(d*d for d in dots)
            if 4*cross>m*m:continue
            eligible+=1
            residual=F(m-sum(dots),m)
            if abs(residual)<=2:continue
            activated+=1
            s=m-F(cross,m)
            increment=residual**2/s
            assert increment>F(4,m)
            assert F(t,m)+increment<=F(2*(t+1),m)
            c=residual/s
            w=[F(int(j==0))-F(z[j],m)-c*(v[j]-F(sum(d*h[j] for d,h in zip(dots,H)),m)) for j in range(m)]
            assert sum(a*b for a,b in zip(w,v))==0
            assert all(sum(a*b for a,b in zip(w,h))==0 for h in H)
            assert 1-w[0]==F(t,m)+increment
    assert activated>0
    return dict(well_conditioned=eligible,violations_if_stop_early=activated,closed=activated)

def pure():
    # Exact hypergeometric probabilities conditioned on a bad first entry.
    ntests=checkpoint=0
    for n in (65,143,257,501,1024):
        for d in (F(1),F(2,3),F(1,2),F(1,3),F(1,4),F(1,8),F(1,10)):
            for b in sorted(set([ceil(n*d/2),ceil(n*d*3/4),ceil(n*d),n])):
                ntests+=1
                failure=F(0)
                r=0
                while (k:=ceil((64<<r)/d))<n:
                    p=F(sum(comb(b-1,j-1)*comb(n-b,k-j) for j in range(1,ceil(k*d/4))),comb(n-1,k-1))
                    assert p<=F(4*n,k*b)
                    failure+=p
                    assert ceil((128<<r)/d)<=2*k
                    checkpoint+=1
                    r+=1
                assert 4*failure<=1
        for a in range(1,n):
            s=F(a,n)
            # Floor without the extra one fails to separate closed intervals.
            assert F(int(n*s)+1,n)>s and F(int(n*s),n)==s
    return dict(thresholds=ntests,prefixes=checkpoint,tied_endpoints=sum(n-1 for n in (65,143,257,501,1024)))
if __name__=='__main__':print(json.dumps(dict(project=greedy(),pure=pure()),sort_keys=True))
