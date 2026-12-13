"""Finite checks of the near-indifference proof. Standard library only."""
from itertools import permutations, product
from math import comb, factorial, sqrt, prod, perm
from random import Random
from collections import Counter
import json


def contraction_counts():
    cases = 0
    for k in range(1, 7):
        for flip in product(range(2), repeat=k):
            def edges(order):
                return [tuple(sorted((2*order[j]+1-flip[j], 2*order[j+1]+flip[j+1])))
                        for j in range(k-1)]
            first = edges(range(k))
            counts = Counter()
            for pi in permutations(range(k)):
                second = edges(pi)
                j = k-1-len(set(first).intersection(second))
                counts[j] += 1
                # In the union of two matchings any redundant join closes one cycle.
                parent = list(range(2*k))
                def find(i):
                    while parent[i] != i:
                        i = parent[i]
                    return i
                loops = 0
                for a,b in first+second:
                    x,y = find(a),find(b)
                    if x == y:
                        loops += 1
                    else:
                        parent[x] = y
                assert 2*loops <= 2*k-2-j
                cases += 1
            for j,count in counts.items():
                assert count <= comb(k-1,j)*2**(j+1)*factorial(j+1) <= 2*(4*k)**j
    return cases


def exact_second_moments():
    # Three independent 2x2 sign matrices, with entry magnitudes 1,2,3,4.
    # Compare direct mean square to the symmetric tensor formula in integers.
    T = 3
    trials = tests = 0
    amp = (1,2,3,4)
    mats = [tuple(a*b for a,b in zip(u,amp))
            for u in product((-1,1), repeat=4)]
    def orientations(m):
        a,b,c,d=m
        return (m,(a,c,b,d))
    mats=list(map(orientations,mats))
    base = [orientations(tuple(int(i==j) for i in range(4))) for j in range(4)]
    for k in (2,3):
        inj = list(permutations(range(T), k))
        for flips in product((0,1), repeat=k):
            def scalar(u):
                x,y=1,2
                for l in reversed(range(k)):
                    a,b,c,d = u[l][flips[l]]
                    x,y=a*x+b*y,c*x+d*y
                    if l:
                        x,y=x+2*y,-2*x+y
                return 3*x-y
            ten={p: scalar([base[i] for i in p]) for p in product(range(4),repeat=k)}
            def formula(variances):
                return perm(T,k)*sum(
                    a * prod(variances[i] for i in p)
                    * sum(ten[pi] for pi in permutations(p))
                    for p,a in ten.items())
            expected=formula([a*a for a in amp])
            iso=formula([max(amp)**2]*4)
            assert expected<=iso
            s1=s2=0
            for val in product(mats,repeat=T):
                score=sum(scalar([val[i] for i in p]) for p in inj)
                s1+=score
                s2+=score**2
                trials+=1
            assert s1==0 and s2==expected*len(mats)**T
            tests+=1
    # Without injectivity the mean of e1^T E E^T e1 is strictly positive.
    assert sum(m[0][0]**2+m[0][1]**2 for m in mats)==5*len(mats)
    return tests,trials


def trials():
    # Evaluate only D^T D=(L^2 I+B_0 B_0^T)^(-1) to avoid a square-root routine.
    rng=Random(1771)
    def trans(A):return list(map(list,zip(*A)))
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    def norm(x):return sqrt(dot(x,x))
    def mv(A,x):return [dot(r,x) for r in A]
    def mm(A,B):return [mv(trans(B),r) for r in A]
    def vec(x,y,d=1):return [a+d*b for a,b in zip(x,y)]
    def add(A,B,d=1):return [vec(r,s,d) for r,s in zip(A,B)]
    def mul(c,A):return [[c*v for v in r] for r in A]
    def outer(x,y):return [[a*b for b in y] for a in x]
    def fro(A):return sqrt(sum(dot(r,r) for r in A))
    def inv(A):
        X=[r+e for r,e in zip(A,I)]
        for i in range(n):
            j=max(range(i,n),key=lambda j:abs(X[j][i]))
            X[i],X[j]=X[j],X[i]
            X[i]=[a/X[i][i] for a in X[i]]
            for j in range(n):
                if j!=i:X[j]=vec(X[j],X[i],-X[j][i])
        return [r[n:] for r in X]
    def coeff(t):
        a=[0]*(t+1)
        for j in range(t+1):
            for k in range(t-j+1):
                a[j+k]+=(-1)**(j+k)*comb(2*t+1,2*j+1)*comb(t-j,k)/(4**(j+k)*(2*t+1))
        assert a[0]==1
        return [-v for v in a[1:]]
    count=0
    for i in range(180):
        n=rng.choice([2,3,5,7,9])
        g=[1/sqrt(n)]*n
        I=[[int(j==l) for j in range(n)] for l in range(n)]
        P=add(I,outer(g,g),-1)
        def action():
            a=[rng.uniform(.2,1) for j in g]
            return [v/dot(g,a) for v in a]
        def mat():return [[rng.uniform(-1,1) for j in g] for k in g]
        x,y=action(),action()
        c=max(norm(x),norm(y),1)
        L=rng.uniform(.2,2)
        eps=rng.uniform(.1,1)
        eta=eps/(100*c)
        v=rng.uniform(-.2,.2)
        F=mm(mm(add(I,outer(g,x),-1),mat()),add(I,outer(y,g),-1))
        M=add(mul(.7/(sqrt(n)*max(abs(a) for r in F for a in r)),F),mul(v,outer(g,g)))
        E=mat()
        # Perturbation may change game value. For this algebraic check v is the reference scalar.
        if i%2:M=add(M,E,eta/(c*fro(E)))
        assert norm(vec(mv(M,y),g,-v))<=eta+1e-10
        assert norm(vec(mv(trans(M),x),g,-v))<=eta+1e-10
        E=mat()
        M0=add(M,E,L/fro(E))
        B=mm(mm(P,M),P)
        B0=mm(mm(P,M0),P)
        x0=g if norm(mv(P,mv(trans(M0),g)))<=c*L+eta else x
        K=add(mul(L*L,I),mm(B0,trans(B0)))
        C=inv(K)
        dx=vec(x0,x,-1)
        assert dot(dx,mv(K,dx))<=(5*c*L)**2+1e-10
        Q=mm(mm(trans(B),C),B)
        f=mv(P,mv(M,g))
        f=[-a for a in f]
        h=mv(trans(B),mv(C,f))
        for t in [1,2,3,5,9]:
            w=[0]*n
            for a in reversed(coeff(t)):w=vec(mv(Q,w),h,a)
            res=vec(mv(B,w),f,-1)
            assert sqrt(abs(dot(res,mv(C,res))))<=2*c/(2*t+1)+eta/L+1e-8
            assert norm(w)<=2*c+t*eta/L+1e-8
            z=vec(g,mv(P,w))
            val=dot(x0,mv(M,z))
            assert abs(val-v)<=5*c*L*(2*c/(2*t+1)+eta/L)+eta*norm(z)+1e-8
            count+=1
    return count


if __name__=='__main__':
    pairs=contraction_counts()
    stats,states=exact_second_moments()
    print(json.dumps({"relative_permutations":pairs,"exact_tensor_moments":stats,
                      "mask_states":states,"preconditioned_cases":trials(),
                      "repeated_index_bias_rejected":True},sort_keys=True))

