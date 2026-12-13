"""Exact checks for the restrictions in H.4 and the four-group test in H.6."""
from fractions import Fraction as F
from itertools import product
import json
def main():
    out = {'positive_targets':0,'strict_inequality':0,'gate_pairs':0,
           'independence_failures':0,'constant_product':0}
    for d in range(1,6):
        for z in product((F(1,3), F(1), F(2)), repeat=2*d):
            b,c = z[:d],z[d:]
            norm = sum(x*x for x in b)*sum(y*y for y in c)
            val = norm*sum(1/(x*y)**2 for x,y in zip(b,c))
            assert val >= d**3
            out['positive_targets']+=1
            out['strict_inequality']+=int(val>d**3)
            if len(set(b))==1 and len(set(c))==1:
                assert val == d**3
                out['constant_product']+=1
    for a,b in product((F(1,10), F(1,20), F(1,50)),(F(8),F(0),F(-5))):
        law=[(x,(1+x*a*b)/2) for x in (-1,1)]
        mean=sum(px*py*(x/a)*(y/a-8)/65 for x,px in law for y,py in law)
        assert mean == int(b == -5)
        out['gate_pairs']+=1
        coupled=sum(px*(x/a)*(x/a-8)/65 for x,px in law)
        assert coupled != mean
        out['independence_failures']+=1
    # Exact floor and domain inequalities for the reduction to the smaller game.
    out['dimension_transfers']=0
    for N in (1,2,5,7,31,80,501,4000):
        for den in range(2,86):
            for num in range(1,den):
                s=F(num,den); n0=min(N,1//(s*s))
                scaled=N/(1+N*s*s)
                assert 1<=n0<=N and n0*s*s<=1 and scaled/2<=n0<=2*scaled
                out['dimension_transfers']+=1
    print(json.dumps(out,sort_keys=True))
if __name__=='__main__': main()
