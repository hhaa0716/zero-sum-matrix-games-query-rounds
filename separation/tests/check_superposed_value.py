"""Finite algebra checks for the superposed-chain game.
The script verifies deterministic identities and small multiset examples.
It does not establish asymptotic estimates, posterior bounds or the theorem.
Python 3, standard library.
"""
from fractions import Fraction as F
from itertools import product
from math import erfc, sqrt, comb, e, log
import json


def projections():
    strong=weak=bad=0
    for d in range(1,7):
        m=d+1
        # Work in scaled coordinates z_j=U_j/u_j, y_i=sqrt(d)V_i.
        # Check arbitrary column averages and the two terminal targets.
        for z in product((-2,0,3),repeat=m):
            anchor=8-8*z[0]
            intermediate=8*sum(z[i]-z[i+1] for i in range(d))
            terminal=-5+6*z[-1]
            mix=(anchor+intermediate+F(8,6)*terminal)/(2+F(8,6))
            assert mix==F(2,5) and max(anchor,intermediate,terminal)>=mix
            strong+=1
        # Weak strategy uses U=u, so z_j=1 in every coordinate.
        for y in product((-3,0,1),repeat=d):
            for raw in (-9,-5,0,5,9):
                clipped=max(-5,min(5,raw))
                slopes=[0]*m
                slopes[0]-=8
                for i in range(d):
                    slopes[i]+=8*y[i]
                    slopes[i+1]-=8*y[i]
                slopes[-1]+=clipped
                assert 8-5+sum(slopes)==clipped-5<=0
                bad+=raw>5
                weak+=1
        # Norms squared of the two simultaneous targets.
        assert F(d,d)==1 and 2+F(d-1,m)<3
        for j in range(m):
            inv_square=1 if j in (0,d) else m
            # 2d independent Gaussian components are summed /sqrt(2d).
            desired=64*d*inv_square
            per_component=128*d*d*inv_square
            assert F(per_component,2*d)==desired
        assert sum(F(1,2*d) for _ in range(2*d))==1
    assert erfc(sqrt(3/2))/2 > .04
    # Old success threshold would exceed the table guarantee.
    assert F(2,5)**2 < 6*F(21,100)**2
    assert F(2,5)**2 > 2*F(22,7)*F(14,100)**2
    return dict(strong=strong,weak=weak,unclipped_counterexamples=bad)


def multisets():
    cases=0
    for n,q in product(range(1,40),range(1,300)):
        assert log(comb(3*n+q-1,q)) <= q*log(e*(1+3*n/q))
        cases+=1
    assert F(4,4*10**9)*100**2 < F(1,9600)
    # Binomial lower tail from p>=rho/24 gives threshold n*rho/48.
    assert F(1,24*8)==F(1,192)
    return dict(small_multisets=cases)


def priors():
    atom=F(1,10)+(F(61,10)/18)**2/2
    clip=F(25,2)/F(3,2)**2
    assert atom<F(16,100) and clip>5
    return dict(lower_density_exponent=str(atom),weak_gaussian_exponent=str(clip))


if __name__=="__main__":
    print(json.dumps(dict(projections=projections(),multisets=multisets(),priors=priors()),sort_keys=True))
