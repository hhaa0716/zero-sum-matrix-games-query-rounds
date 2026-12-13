"""Finite checks for the graph-model counterexamples. Pure standard library."""
from fractions import Fraction as F
from itertools import product
from math import comb
from collections import Counter
import json


def prefixes(n, r, a, bit):
    # Number of completions, divided by number of rows of the given sign.
    ones = (n+bit*r)//2
    def allowed(j):
        return F(comb(n-a, ones-j),comb(n,ones)) if 0<=ones-j<=n-a else F(0)
    return {z:allowed(sum(z)) for z in product((0,1), repeat=a)}


def check_prefixes():
    cases=0
    for r in range(3, 21):
        n=r*r
        for a in range(1,min(n//8,9)+1):
            p,q=[prefixes(n,r,a,b) for b in (-1,1)]
            assert sum(p.values())==sum(q.values())==1
            common = {z:min(p[z],q[z]) for z in p}
            flag = 1-sum(common.values())
            assert flag==sum(abs(p[z]-q[z]) for z in p)/2
            assert 0<flag<1 and flag**2 <= F(16*a,n)
            for law in p,q:
                residual={z:(law[z]-common[z])/flag for z in p}
                assert sum(residual.values())==1 and min(residual.values())>=0
                for z in p:
                    assert law[z] == (1-flag)*(common[z]/(1-flag))+flag*residual[z]
            cases+=len(p)
    return cases


def check_codes():
    # Even parity code in each group of four columns, hence 3-wise independence.
    n=16
    signs = list(range(1<<n))
    valid=[x for x in signs if all(((x>>(4*i))&15).bit_count()%2==0 for i in range(n//4))]
    assert len(valid)==2**12
    def seen(x,seed,k):
        left = list(range(n)); index=seed; ans=0
        for j in range(k):
            address=left.pop(index%len(left))
            bit=(x >> address)&1
            ans=2*ans+bit
            index=seed*(5+bit)+index*3+ans+address
        return ans
    for seed in range(16):
        law=Counter(seen(x,seed,3) for x in valid)
        assert len(law)==8 and set(law.values())=={len(valid)//8}
    # Negative control. On a fourth fixed coordinate the laws can differ.
    assert not any((x&15).bit_count()%2 for x in valid)
    assert sum((x&15).bit_count()%2 for x in signs)*2==len(signs)
    # x dot any codeword obeys the claimed distance inequality.
    for x in (1,17,273,4369):
        d=min((x^z).bit_count() for z in valid)
        assert d==sum(((x>>(4*i))&15).bit_count()%2 for i in range(4))
        assert max(n-2*(x^z).bit_count() for z in valid)==n-2*d
    return len(valid), 16


def known_layer():
    for r in range(1, 51):
        n=r*r
        m=F(1,r)
        # First product has one nonzero coordinate with mass m.
        y=min(1,m/r)
        assert y==F(1,n)
        y=min(1,n*y/r)
        assert y==F(1,r)
        y=min(1,n*y/r)
        assert y==1
    return 50


if __name__=='__main__':
    print(json.dumps({"prefixes":check_prefixes(),"code":check_codes(),"rank_one":known_layer()}))
