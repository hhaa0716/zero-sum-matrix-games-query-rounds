"""Exact finite checks of the two binary threshold gadgets and the outer mixture."""
from fractions import Fraction as F
from itertools import product
import json

def check(A, x, y, v):
    assert sum(x)==sum(y)==1 and min(x+y)>=0
    assert all(sum(y[j] for j,a in enumerate(row) if a)<=v for row in A)
    assert all(sum(x[j] for j,a in enumerate(col) if a)>=v for col in zip(*A))

def equilibrium2(A):
    for i,j in product(range(2),repeat=2):
        if min(A[i])==A[i][j]==max(r[j] for r in A):
            return [F(1-i),F(i)], [F(1-j),F(j)], F(A[i][j])
    return [F(1,2)]*2, [F(1,2)]*2, F(1,2)

def f(t):
    return t/(1+t)

def gadget(A,x,y,v,k):
    l=len(A)
    n=2*l
    assert 0<=k<=l
    b=F(k,n)
    t=1/(2*(1-b))
    def entry(i,j):
        if j>=2*n:
            return entry(i,j-2*n)
        if i<n:
            return A[i//2][j//2] if j<n else 0
        if i<2*n:
            return int(i%2==j%2) if j<n else int((i-j)%n<k)
        return int(j>=n)
    M=[[entry(i,j) for j in range(3*n)] for i in range(3*n)]
    z=f(max(t,v))
    def duplicated(q):
        return [w*(1-z)/2 for w in q for _ in range(2)]
    if v<=t:
        u=[F(0)]*n+[2*z/n]*n+[(1-2*z)/n]*n
    else:
        u=duplicated(x)+[F(0)]*n+[z/n]*n
    w=duplicated(y)+[z/n]*n+[F(0)]*n
    check(M,u,w,z)
    assert max(u)<=max(max(x), F(1,n))
    assert max(w)<=max(max(y), F(1,n))
    return M,u,w,z

def run():
    counts=dict(single=0,double=0,outer=0,threshold_pairs=0,quarter_failures=0,
                word_checks=0,consistent_ranges=0)
    for entries in product(range(2),repeat=4):
        A=[entries[:2],entries[2:]]
        x,y,v=equilibrium2(A)
        check(A,x,y,v)
        for k in range(3):
            M,u,w,z=gadget(A,x,y,v,k)
            counts['single']+=1
            B=[[1-e for e in row] for row in zip(*M)]
            check(B,w,u,1-z)
            for k2 in range(len(B)+1):
                G,s,t,r=gadget(B,w,u,1-z,k2)
                counts['double']+=1
                assert F(1,3)<=r<=F(1,2)
                p=7
                rho=F(2,p)
                alpha=rho/(rho+r)
                C=[[int((i-j)%p<2) for j in range(p)] for i in range(p)]
                H=[row+[0]*p for row in G]+[[0]*len(G)+row for row in C]
                check(H,[a*alpha for a in s]+[(1-alpha)/p]*p,
                      [a*alpha for a in t]+[(1-alpha)/p]*p, r*alpha)
                counts['outer']+=1
    for i in range(1,121):
        a=F(1,i)
        for j,k in product(range(11),repeat=2):
            t1=F(1,2)+(40+j)*a/1000
            t2=1-f(F(1,2)+(90+k)*a/1000)
            v1=f(1-f(t1))
            v2=f(t2)
            assert F(1,2)<=min(t1,t2)<=max(t1,t2)<=1
            assert v1-v2>=a/400
            assert f(t1)>F(1,4) # A zero input would defeat the quarter-block variant.
            counts['threshold_pairs']+=1
            counts['quarter_failures']+=1
    for q in range(1,201):
        eta=F(1,q)
        K=F(10**6*q*q)
        N=10**30
        m=eta*N//100
        M=N-36*m
        rho=F(1+M*eta//(10**5*K), M)
        assert eta/(10**5*K)<=rho<=2*eta/(10**5*K)
        assert max(3*rho*K/m,F(1,M))<=(1+eta)/N
        counts['consistent_ranges']+=1
    for t in range(14,30):
        N=t*t
        low,high=N//2-t,N//2+t
        assert (high-low)**2>N
        for seen in range(N//8):
            for successes in range(seen+1):
                p=F(low-successes,N-seen)
                q=F(high-successes,N-seen)
                assert F(1,4)<=p<=q<=F(3,4)
                assert N*(q-p)**2<=6
                counts['word_checks']+=1
    print(json.dumps(counts,sort_keys=True))

if __name__=='__main__':run()
