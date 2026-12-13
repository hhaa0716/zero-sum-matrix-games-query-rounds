"""Finite rational checks for the single-scale interpolation filter."""
from fractions import Fraction as F
from math import prod
import json


def T(j,x):
    a,b=F(1),x
    for _ in range(j):
        a,b=b,2*x*b-a
    return a


def cutoff(t,b,a,j):
    z=(b*b+a*a-2*t*t)/(b*b-a*a)
    z0=(b*b+a*a)/(b*b-a*a)
    return (T(j,z)/T(j,z0))**2


def run():
    out=dict(node_grids=0,matched_moments=0,outer_checks=0,
             signed_filter_rejected=0,oversized_degree_rejected=0,
             extrapolation_rejected=0,exponent_checks=0)
    for L in range(2,10):
        for h in (1,2):
            nodes=[-11-F(2*j,8*h-1) for j in range(8*h)]
            nodes += [F(64*sign*j,h) for j in range(h+1,h+2*L+1) for sign in (-1,1)]
            b=max(nodes)
            f=lambda t: cutoff(t,b,b/4,L//2)
            coeff={t:prod(s/(s-t) for s in nodes if s!=t) for t in nodes}
            assert f(0)==1 and 4*(L//2)+L<len(nodes)
            assert all(0<=f(t)<=1 for t in nodes)
            for t in nodes:
                if abs(t)>=b/4:
                    # Exact bound (1/4 = a/b and exp(-2 artanh(1/4)) = 3/5).
                    assert f(t)<=4*F(3,5)**(2*(L//2))
                    out['outer_checks']+=1
            signed={t:coeff[t]*f(t) for t in nodes}
            signed[0]=F(-1)
            assert sum(x for x in signed.values() if x>0)>=1
            assert sum(abs(x) for x in signed.values())<=1+sum(abs(x) for x in coeff.values())
            for m in range(L+1):
                assert sum(w*(t+12)**m for t,w in signed.items())==0
                out['matched_moments']+=1
            # Removing the square admits negative weights at some interior points.
            assert min(T(L//2,F(-1)+F(j,16)) for j in range(33))<0
            out['signed_filter_rejected']+=1
            # At the first out-of-range degree, the interpolation error is nonzero.
            big=len(nodes)//4
            assert 4*big==len(nodes)
            assert sum(w*cutoff(t,b,b/4,big) for t,w in coeff.items())!=1
            out['oversized_degree_rejected']+=1
            assert f(2*b)>1
            out['extrapolation_rejected']+=1
            out['node_grids']+=1
    for L in range(3,2003):
        assert F(4*(L//2)*1000,3*L)>102
        assert 4*(L//2)+L<4*L
        out['exponent_checks']+=2
    return out


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
