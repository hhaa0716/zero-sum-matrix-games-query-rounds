"""Finite probes for the separate reverse test, not an asymptotic proof."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import sqrt,log
import json

def signatures():
    # Representatives are recovered globally. Select a rectangle uniformly,
    # then a uniform two-element subset of represented original classes.
    n=0
    classes=(0,1,2,2,2,3,3)
    for word in set(permutations(classes)):
        reps={word.index(i):i for i in range(4)}
        prob={x:F(0) for x in combinations(range(4),2)}
        for rect in combinations(range(len(word)),4):
            z=sorted(reps[i] for i in rect if i in reps)
            if len(z)<2:continue
            for p in combinations(z,2):
                prob[p]+=F(2,len(z)*(len(z)-1))
        assert len(set(prob.values()))==1
        n+=1
    return n

def calibration():
    # h=4, independent sign coordinates. Test a terminal row with the
    # conditional mean model and the weight on an auxiliary row.
    cases=wrong=0
    gate=F(1,20)
    w=(F(-1),F(1,2),F(3,4),F(2))
    for z in product((F(-1),F(0),F(1,2)),repeat=4):
        dot=sum(x*y for x,y in zip(z,w))
        diag=sum((x*y)**2 for x,y in zip(z,w))
        for B in (F(-2),F(3)):
            model=[gate*(B*u-5) for u in w]
            total=F(0)
            for signs in product((-1,1),repeat=4):
                pr=F(1)
                for m,x in zip(model,signs):pr*=F(1+x*m,2)
                vals=[(x+5*gate)*v for x,v in zip(signs,z)]
                total+=pr*(sum(vals)**2-sum(v*v for v in vals))
            assert total==gate**2*B**2*(dot**2-diag)
            if total!=gate**2*B**2*dot**2:wrong+=1
            cases+=1
    for u in (-8,-5,0,8):
        v=gate*u
        law=[(s,F(1+v*s,2)) for s in (-1,1)]
        G=sum(p*q*(x/gate)*(y/gate-8)/65 for x,p in law for y,q in law)
        assert G==F(u*(u-8),65)
    return dict(cases=cases,unremoved_diagonal=wrong)

def deletion():
    # Cauchy bound on exact deletion of arbitrary rows, including
    # adversarial removal of one sign interval.
    n=0; v=(-6,-6,-1,2,3,4,6,6)
    for selected in product((0,1),repeat=len(v)):
        lost=sum(i*j*j for i,j in zip(selected,v))
        assert lost*lost<=sum(selected)*sum(j**4 for j in v)
        n+=1
    return n

def windows():
    checks=0
    # Compare cost via logs with X=exp(10^10), sin threshold exponents,
    # and the rate of convergence of false positives vs D.
    for q in range(2,102):
        D=10**q
        assert 10**8*D>42*log(D)+2*D
        checks+=1
    assert log(.03)-.66*10**10>-.8*10**10>log(8)-10**10
    return checks

if __name__=='__main__':
    print(json.dumps(dict(representatives=signatures(),calibration=calibration(),
                          deletion=deletion(),windows=windows()),sort_keys=True))

