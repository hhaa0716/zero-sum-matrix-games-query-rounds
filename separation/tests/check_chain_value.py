"""Exact checks of the value-event and chain-test arithmetic.
This program does not test asymptotic or adaptive probability statements.
Python 3.11+, standard library.
"""
import json
from fractions import Fraction as F
from itertools import product
from math import prod

def tails():
    cap=F(5)**2/(2*F("2.64")**2)
    atom=F(1,10)+(F("6.1")/F("7.92"))**2/2
    assert cap>F("1.75") and atom<F(".40")
    assert F(8)*F(".41") < 5
    # pi < 22/7 suffices.
    assert F(4,7)**2 > 2*F(22,7)*F(".21")**2
    assert F(3*100**2,4*10**7)<F(1,96)
    assert F(1,2)*F(1,24)*F(1,8)==F(1,384)
    assert F(8,256)*F(22,7)/2<F(1,8)
    assert F(16*22,7*64**2)<F(1,8)
    return dict(weak_exponent=str(cap), strong_exponent=str(atom))

def fourth():
    n=bad=0
    for m in range(1,5):
        # Multiplicities, including repeated columns.
        for w in product((1,2,4),repeat=m):
            for nums in product((1,2,3),repeat=m):
                denom=4**m
                pos=neg=m2=m4=0
                for bits in product((0,1),repeat=m):
                    d=sum(j*(4*b-i) for j,b,i in zip(w,bits,nums))
                    weight=prod(i if b else 4-i for b,i in zip(bits,nums))
                    pos+=weight*(d>0)
                    neg+=weight*(d<0)
                    m2+=weight*d*d
                    m4+=weight*d**4
                assert min(pos,neg)*24>=denom
                assert denom*m4<=6*m2*m2
                assert m2*16==denom*sum(16*j*j*i*(4-i) for j,i in zip(w,nums))
                bad+=(m2!=denom*sum(j*i*(4-i) for j,i in zip(w,nums)))
                n+=1
    assert bad
    return dict(weighted_sums=n,repeated_as_fresh_rejected=bad)

def classes():
    weak=strong=bad=0
    # Weak opponent weights aggregated over rows. The weighted slopes on
    # each U layer telescope. The favorable class need not be predetermined.
    for m in range(2,6):
        for slopes in product((-3,-1,2),repeat=m-1):
            for a,b in product((0,1,2),(-5,0,5)):
                V=(a,)+slopes+(0,)
                weights=[8*m*(V[j+1]-V[j]) for j in range(m)]
                weights[-1]+=b
                base=8*a-F(5,m)
                vals=[base+x for x in weights]
                assert sum(vals)<=0 and min(vals)<=0
                j=vals.index(min(vals))
                step=F(-1 if weights[j]>0 else 1,10)
                assert vals[j]+weights[j]*step<=0
                weak+=1
        # Fixing U_0 at 0.9 while using equal column-block masses fails.
        bad+=8-8*F(9,10)>0
        for us in product((-3,0,2),repeat=m):
            lines=[(8-8*m*us[0],0)]
            for j in range(1,m):
                slope=8*m*(us[j-1]-us[j])
                lines.append((slope,slope))
            lines.append((-F(5,m)+6*us[-1],us[-1]))
            assert (sum(v for v,_ in lines[:-1])+F(8*m,6)*lines[-1][0])/(m+F(8*m,6))==F(4,7*m)
            v,slope=max(lines)
            assert min(v,v+abs(slope)*F(1,10))>=F(4,7*m)
            strong+=1
    return dict(weak=weak,strong=strong,imbalanced_blocks_rejected=bad)

def reverse():
    # Check the claimed deterministic envelope, using rational proxies.
    valid=bad=0
    for m,xi,lam in product(range(2,33),(2,3,7,101),(2,3,10)):
        r=lam*xi**4
        z=2+F(r,xi**2)
        for _ in range(1,m):
            v=2+z/xi**2
            z=2+r*v/xi**2
        assert z<=8*xi**2*lam**m
        bad+=(z>8*xi**2*lam**(m-1))
        valid+=1
    assert bad
    return dict(depths=valid,missing_last_factor_rejected=bad)

print(json.dumps(dict(tails=tails(),fourth=fourth(),classes=classes(),reverse=reverse()),sort_keys=True))
