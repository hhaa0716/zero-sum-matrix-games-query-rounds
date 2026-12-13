"""Exact rational checks for the variable dilution in the almost-uniform game.
The finite scale grid uses X=10^200 and K=10^40, so K=10^6 X^(17/100).
The symbolic log checks cover the much larger fixed X in the theorem.
"""
from fractions import Fraction as F
from math import isqrt
import json

def ceil(x):
    return -(-x.numerator//x.denominator)

def f(t):
    return t/(1+t)

def choose_t(lo,hi,base):
    # b=j/(2*base), t=1/(2(1-b))=base/(2*base-j).
    j=ceil(2*base-base/lo)
    assert 0<=j<=base
    t=F(base,2*base-j)
    assert lo<=t<=hi
    return t

def check(N,eta):
    assert eta**8*N>=1 and 0<eta<=1
    X=10**200
    K=10**40
    m=int(eta**4*N/200)
    n=m//3
    copies=ceil(eta**(-3))
    M=m*copies
    assert 400*m>=eta**4*N and 200*m<=eta**4*N
    assert 400*400*m*m>=N
    assert eta**(-3)<=copies<=2*eta**(-3)
    assert eta*N/400<=M<=eta*N/100
    rem=N-36*M
    assert rem*25>=16*N
    assert F(1,rem)<=(1+eta)/N
    assert 3*2*eta/(10**5*M)<=F(24,1000*N)
    lo=eta/(10**5*K)
    assert rem*lo>=1
    rho=F(ceil(rem*lo),rem)
    assert lo<=rho<=2*lo and rho<=F(1,2)
    assert 3*rho*K/M<=(1+eta)/N
    a_lo=F(10**100, isqrt(n)+1)
    a_hi=F(10**100, isqrt(n))
    assert a_hi<F(1,1000)
    half=F(1,2)
    t1=choose_t(half+F(4,100)*a_hi, half+F(5,100)*a_lo, m)
    t2=choose_t(1-f(half+F(10,100)*a_lo),1-f(half+F(9,100)*a_hi),6*m)
    weak=f(1-f(t1))
    strong=f(t2)
    assert F(1,3)<=strong<weak<=F(1,2)
    assert weak-strong>=a_hi/400
    for v in (weak,strong):
        lam=rho/(v+rho)
        assert lam*v==(1-lam)*rho
        assert max(lam*K/M, (1-lam)/rem)<=(1+eta)/N
    gap=weak*rho/(weak+rho)-strong*rho/(strong+rho)
    assert gap>=a_hi*rho*rho/1600
    assert N*(a_lo*rho*rho/1600)**2>1
    # Without copies the claimed bound on the maximal probability can fail.
    fail_no_copies=rho/(weak+rho)*K/m>(1+eta)/N
    # The old larger dimension with fixed X cannot certify the required gap.
    old_n=int(eta*N/100)//3
    old_a_hi=F(10**100,isqrt(old_n))
    old_gap_cert=old_a_hi*rho*rho/1600
    return fail_no_copies,N*old_gap_cert**2<1

def symbolic():
    # Sufficient symbolic certificate at X=exp(10^10), N>=exp(3*10^10).
    # 2<log 10<3, log 400<7, n>=m/4>=sqrt(N)/1600.
    x=10**10
    l=3*x
    kmax=18+17*x//100
    assert F(l,2)-8>x+100 # n is much larger than X.
    assert F(7*l,8)-1-15-kmax>0 # rem*eta/(10^5 K)>1.
    assert F(16*x,100)-26*3>0 # 10^-26 X^.16>1.
    assert 600*10**8>1600**2 # sqrt(600)/1600 * 10^-22 > 10^-26.
    return 4

def run():
    trials=endpoints=badcopy=badscale=0
    for r in (65,66,70,80,100,130,180):
        N=10**(8*r)
        etas={F(1,10**r), F(1), F(1,2), F(999,1000), F(99,100)}
        for j in range(1,r+1,4):
            etas.add(F(1,10**j))
            etas.add(F(13,9*10**j))
        for eta in etas:
            x,y=check(N,eta)
            trials+=1
            badcopy+=int(x)
            badscale+=int(y)
            endpoints+=int(eta**8*N==1)
    assert endpoints==7 and badcopy>0 and badscale>0
    print(json.dumps(dict(trials=trials,endpoints=endpoints,
                         missing_copies_rejected=badcopy,
                         old_dimension_insufficient=badscale,
                         symbolic_scale_checks=symbolic()),sort_keys=True))
if __name__=='__main__':run()
