"""Small exact checks of the average-violation argument. Python 3.11+."""
from fractions import Fraction as F
from itertools import product
from math import log
import json

def check():
    signs=(-1,1)
    shifted=0
    for count in range(1,6):
        for a in product((0,1,2),repeat=count):
            if sum(a)==0: continue
            for bias in range(-3,4):
                z=[bias+sum(x*y for x,y in zip(a,v)) for v in product(signs,repeat=count)]
                m2=F(sum(i*i for i in z),len(z))
                m4=F(sum(i**4 for i in z),len(z))
                assert m2>0 and m4<=3*m2*m2
                assert F(sum(4*i*i>m2 for i in z),len(z))>=F(3,16)
                shifted+=1
    # Toy two-row adaptive tree. Read a complementary copy in the first row.
    # Then read the same or a different column in the other row and revisit row one.
    trees={}
    for seq in product((0,1),repeat=8):
        first=1-seq[1]
        second=seq[4+first*2]
        third=seq[2+second]
        rec=(first,second,third)
        trees.setdefault(rec,[]).append((seq[:4],seq[4:]))
    for rec,pairs in trees.items():
        left,right=map(set,zip(*pairs))
        assert len(left)*len(right)==len(pairs)==32
        assert set(product(left,right))==set(pairs)
    # The conditional fourth-moment test is not valid for expected signed gaps.
    # Uniformly taking a column of a balanced row can give mean zero signed gap.
    assert sum((-1,1))==0 and sum(max(a,0) for a in (-1,1))==1
    # Chernoff rate for p>=3/16 and <=1/16 exceptions is m/24.
    c=1e-10; ratio=65536*c
    multiset_rate=ratio*(1+log(1+1/ratio))
    assert multiset_rate<1/(24*5)
    assert F(144*32,65536)+F(9,65536)<1
    for n in range(32,3072):
        for K in (2,3,5,20):
            m=(n//K)//4
            if not m: continue
            assert (n-2)//(2*m)>=F(n,4*m)
    return dict(shifted_sums=shifted,adaptive_leaves=len(trees),
                multiset_rate_below_chernoff=True,negative_control_signed=True)
if __name__=='__main__': print(json.dumps(check(),sort_keys=True,indent=2))
