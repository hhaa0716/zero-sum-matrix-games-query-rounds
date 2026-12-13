"""Finite checks of the one-candidate correction bound. Python 3.11+, standard library.
The updates in check_weights use binary64, all other checks use exact arithmetic.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log, sqrt, comb
import json


def clamp(x):
    return min(max(x, F(0)), F(1))


def check_clip():
    count = witnesses = wrong_oracle = zeros = ones = 0
    grid = [F(k,4) for k in range(5)]
    for X,B,v,w,alpha in product(grid,grid,grid,grid[1:-1],grid[1:]):
        p = clamp((v-(1-w)*B)/w)
        zeros += p==0
        ones += p==1
        D = X-p
        own = D*(w*p+(1-w)*B-v)
        assert own>=0
        r = alpha*X+(1-alpha)*B-v
        cmp = D*(alpha*p+(1-alpha)*B-v)
        assert cmp==D*r-alpha*D*D
        if r>0:
            witnesses+=1
            assert cmp<=r-alpha*D*D
            # Substituting the observed value for the prediction in H loses
            # the beneficial quadratic term.
            wrong_oracle += D*r>r-alpha*D*D
        count+=1
    assert min(zeros,ones,wrong_oracle)>0
    return dict(pointwise=count,strong=witnesses,reject_observed_H0=wrong_oracle)


def check_weights():
    cases = phases = 0
    # Exact-correction examples. An interior mixture of candidate and complement
    # has payoff 1/2 everywhere, and all auxiliary means are at most v.
    for alpha in (0.25, 0.5, 0.75):
        for idx in range(1,15):
            X = [float((idx>>i)&1) for i in range(4)]
            if sum(X)<3:
                continue
            B = [[(0.5-alpha*x)/(1-alpha) for x in X],[0.0]*4]
            if alpha==0.75:
                X=[0.62+0.38*x for x in X]
                B=[[0.0]*4,[0.0]*4]
            v=0.45
            assert all(sum(b)/4<=v for b in B)
            L=1+log(len(B)+1)
            for seq in product(range(4),repeat=4):
                b=L
                w=[1/3]*3
                V=R=reg=cost=0.0
                for j in seq*16:
                    if cost>=b:
                        b*=2
                        cost=0.0
                        phases+=1
                        w=[1/3]*3
                    p=min(1,max(0,(v-sum(a*r[j] for a,r in zip(w[1:],B)))/w[0]))
                    D=X[j]-p
                    g=[D*(h-v) for h in [p,B[0][j],B[1][j]]]
                    own=sum(a*u for a,u in zip(w,g))
                    cmp=alpha*g[0]+(1-alpha)*g[1]
                    assert own>=-1e-13
                    R+=alpha*X[j]+(1-alpha)*B[0][j]-v
                    V+=D*D
                    cost+=D*D
                    reg+=own-cmp
                    assert alpha*V<=reg+R+1e-10
                    assert reg<=11*(L+sqrt(L*V))+1e-10
                    w=[a*exp(-sqrt(L/b)*u) for a,u in zip(w,g)]
                    total=sum(w)
                    w=[a/total for a in w]
                cases+=1
    assert phases>0
    return dict(paths=cases,restarts=phases)


def check_validation():
    # Check the weak decision with D in {-1,0}. Z=p-k/T, P_hat=k/T.
    # Include the k=0 outcome to exercise the additive threshold correction.
    checks=negative=0
    for T in (128,256,512):
        for numerator in range(1,21):
            p=F(numerator,32)
            false=false_uncorrected=F(0)
            for k in range(T+1):
                z=p-F(k,T)
                if z<=0:
                    continue
                pr=comb(T,k)*(p**k)*((1-p)**(T-k))
                if z*z>F(64*(k+64),T*T): false+=pr
                if z*z>F(64*k,T*T): false_uncorrected+=pr
            assert false<F(1,8)
            checks+=1
    # Rare residuals. With k=0 a threshold missing its offset is invalid.
    for T in (4,8,16,32,64):
        p=F(1,T)
        assert (1-p)**T>F(1,8)
        assert p*p<F(64*64,T*T)
        negative+=1
    B=2**20
    assert F(2,B)+F(143,B*B)<=F(1,2**18)
    assert F(260,2**18)+F(16384,B*B)<F(1,8)
    assert F(8,64)/(1-F(1,16))**2<F(1,3)
    assert F(1,15)<F(1,3)
    return dict(binomial=checks,reject_missing_offset=negative)


def check_walsh():
    k,W=3,4
    chi=lambda q,z: (-1)**((q&z).bit_count())
    count=0
    for t in product(range(W),repeat=k):
        for y in product((-1,1),repeat=k):
            if sum(y)<=0:
                continue
            for g,j in product(range(k),range(W)):
                X=y[g]*int(j==t[g])
                U=sum(-y[g]*chi(q,t[g])*chi(q,j) for q in range(1,W))
                V2=sum(y[(g+i)%k]-y[g] for i in range(k))
                assert k*W*X+k*U+V2==sum(y)
                assert F(k*W*X+k*U+V2,4*k*W+4*k)>0
                count+=1
    return dict(strong_coordinates=count)


if __name__=='__main__':
    print(json.dumps(dict(clip=check_clip(),validation=check_validation(),
                          weights=check_weights(),walsh=check_walsh()),sort_keys=True))
