"""Finite checks for hidden rows with a stopped Hellinger comparison.
The adaptive tests are exact finite trees. Real logarithms and roots are
used only to check the entropy and Hellinger estimates numerically.
"""
from fractions import Fraction as F
from math import exp, log, sqrt
from itertools import product
import json

def stopped():
    t,n,h=8,5,4
    cap=t*h//4
    nu=F(-1,4)
    p=F(1,20)
    eps=F(1,64)
    mu=[nu+F(x,256) for x in [3,-1,2,0,-2]]
    # Regularity has to hold on every subset, not just the final mask.
    for z in product([0,1],repeat=n):
        if sum(z)<=h:
            assert sum((x-nu)**2 for x,y in zip(mu,z) if y) <= eps/3*(F(sum(z),h)+p*p)
    P=Q=exP=exQ=ewP=ewQ=F(0)
    kl=hell=chain=0.
    leaves=hit=normal=0
    def go(i,j,counts,a,c):
        nonlocal P,Q,exP,exQ,ewP,ewQ,kl,hell,chain,leaves,hit,normal
        k=sum(counts)
        if counts[i]>=h or k==cap or (k>=3 and j==6):
            leaves+=1
            hit+=int(counts[i]==h and k<cap)
            normal+=int(k<cap and counts[i]<h)
            X=F(k,t*h)
            W=F(counts[i],h)
            P+=a
            Q+=c
            exP+=X*a
            exQ+=X*c
            ewP+=W*a
            ewQ+=W*c
            kl+=float(c)*log(c/a)
            hell+=(sqrt(a)-sqrt(c))**2
            assert n*(W+4*X) >= (n if k==cap or counts[i]==h else counts[i])
            return
        while counts[j]==n:
            j=(j+1)%t
        b=mu[counts[j]] if i==j else nu
        nc=counts.copy()
        nc[j]+=1
        for x in (-1,1):
            p1=(1+x*b)/2
            q1=(1+x*nu)/2
            chain+=float(c*q1)*log(q1/p1)
            nextj=j if x>0 else (j+1+int(k%2))%t
            go(i,nextj,nc,a*p1,c*q1)
    for i in range(t):
        go(i,0,[0]*t,F(1,t),F(1,t))
    assert hit>0 and normal>0 and P==Q==1
    assert ewQ<=F(4,3)*exQ
    assert 0<hell<=kl+1e-12 and abs(kl-chain)<1e-12
    assert kl<=eps*(ewQ+p*p) and exQ<=3*exP+p*p and ewP<=9*exP+4*p*p
    assert max((sqrt(exQ)-sqrt(exP))**2,(sqrt(ewQ)-sqrt(ewP))**2)<=hell+1e-12
    # A rule reading the revealed original position violates the Q comparison.
    assert 1 > F(4,3*t)
    return dict(stopped_leaves=leaves,position_cutoffs=hit,natural_terminations=normal,disclosure_rejected=True)

def shadow():
    # All possible final count profiles under the null run with no position cutoff.
    checks=0
    failures=0
    def profiles(t,cap):
        if t==0:
            yield ()
            return
        for j in range(cap+1):
            for z in profiles(t-1,cap-j):
                yield (j,)+z
    for t in range(2,9):
        h=4
        for v in profiles(t,t*h//4):
            # If the selected position reaches h, its earliest possible
            # group total at that moment is h.
            worst=sum(h if m>=h else sum(v) for m in v)
            assert 3*t*sum(min(m,h) for m in v)<=4*worst
            if any(m>=h for m in v):
                failures+=int(3*t*h>4*h)
            checks+=1
    assert failures
    return dict(paths=checks,disclosure_counterexamples=failures)
def samples():
    # Fraction success, two-sided concentration and the two Chebyshev slack terms.
    assert F(1,8*200*24**2)>F(1,10**6)
    assert max(F(10**4,4*10**12),F(1,10**12))<F(1,10**6)
    checks=bad=0
    for x,y,l in product(range(11),repeat=3):
        x,y,l=F(x,10),F(y,10),F(l,10)
        if l*x+(1-l)*y>F(51,100):
            assert x>F(51,100) or y>F(1,2)
            bad+=int(not(x>F(51,100) and y>F(1,2)))
            checks+=1
    assert bad>0
    return dict(decompositions=checks,conjunction_rejected=bad)

def scales():
    samples=0
    for S in range(300,500,2):
        ell=log(S)
        d=S/ell
        for r in (0,.01,.1,.25,.4,.5,.6,.75,1):
            D=exp(S*r)
            p=(ell/S)**10
            first=p/(S**3/ell**2+D)
            second=D*exp(-S)
            goal=(ell/S)**5/sqrt(exp(S))
            assert abs((d**3*ell+D)/(S**3/ell**2+D)-1)<1e-12
            assert max(first,second)>=goal/2
            if r>=.5: assert second>first
            samples+=1
    return samples

if __name__=='__main__':
    print(json.dumps(dict(tree=stopped(),counts=shadow(),empirical=samples(),scales=scales()),sort_keys=True))
