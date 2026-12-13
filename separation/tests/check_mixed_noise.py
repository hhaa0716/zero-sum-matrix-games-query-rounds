"""Exact finite checks for mixed second and third coefficients.
All matrix entries are integers.  The increment law puts probability
1/8 on each of -2 and 2, and probability 3/4 on 0.  It only tests
algebraic identities, not Gaussian concentration.
"""
from itertools import product
from collections import Counter
import json

def zero(n):
    return [[0]*n for _ in range(n)]

def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def add(*terms):
    return [[sum(a*x[i][j] for a,x in terms) for j in range(len(row))]
            for i,row in enumerate(terms[0][1])]

def edge(n,i,j):
    A=zero(n)
    A[i][j]=A[j][i]=1
    return A

def p2(X,D,a,b):
    return add((1,mul(X[a],X[b])),(-int(a==b),D[a]))

def p3(X,D,a,b,c):
    return add((1,mul(mul(X[a],X[b]),X[c])),
               (-int(a==b),mul(D[a],X[c])),
               (-int(b==c),mul(X[a],D[c])))

def check_words(stats):
    # The fresh channel can be fixed to 0 by relabeling.  The other
    # channels may already have been read on this physical edge.
    n=3
    E=edge(n,0,1); F=mul(E,E)
    J=edge(n,0,2); K=mul(J,J)
    words=list(product(range(3),repeat=3))
    for sig in product((-2,0,2),repeat=5):
        y=(0,*sig[:2]); z=sig[2:]
        X=[add((a,E),(b,J)) for a,b in zip(y,z)]
        D=[add((int(a!=0),F),(int(b!=0),K)) for a,b in zip(y,z)]
        for a,b,c in words:
            A,B,C=[int(h==0) for h in (a,b,c)]
            before=p3(X,D,a,b,c)
            lin=add((A,mul(E,p2(X,D,b,c))),(B,mul(mul(X[a],E),X[c])),
                    (C,mul(p2(X,D,a,b),E)))
            square=add((A*B,mul(F,X[c])),(B*C,mul(X[a],F)))
            mixed=mul(mul(E,X[b]),E)
            assert mixed==add((y[b],E))
            increments=[]
            for v in (-2,0,2):
                Y=[add((1,X[0]),(v,E)),X[1],X[2]]
                G=[add((1,D[0]),(1,F)),D[1],D[2]]
                actual=add((1,p3(Y,G,a,b,c)),(-1,before))
                without=add((v,lin),(v*v-1,square),(A*B*C*(v**3-2*v),E))
                assert actual==add((1,without),(A*C*v*v,mixed))
                stats['third_updates']+=1
                stats['reject_omit_mixed']+=actual!=without
                increments.append(actual)
                if c==0:
                    quadratic=add((1,p2(Y,G,a,b)),(-1,p2(X,D,a,b)))
                    assert quadratic==add((A*v,mul(E,X[b])),
                                          (B*v,mul(X[a],E)),
                                          (A*B*(v*v-1),F))
                    stats['second_updates']+=1
            drift=add((1,increments[0]),(6,increments[1]),(1,increments[2]))
            assert drift==add((8*A*C,mixed))
            stats['drift_identities']+=1
            stats['reject_zero_drift']+=drift!=zero(n)

def embed(S,T):
    # The three physical vertices carry dimensions 2,3,3.
    ans=zero(8)
    for k in range(1,3):
        for i,j in product(range(2),range(3)):
            r=2+3*(k-1)+j
            ans[i][r]=S[0][k]*T[i][j]
            ans[r][i]=S[k][0]*T[i][j]
    return ans

def check_tensor(stats):
    T=([[1,0,0],[0,1,0]],[[0,1,0],[0,0,1]],[[0,0,1],[1,0,0]])
    E=edge(3,0,1);J=edge(3,0,2)
    F=mul(E,E);K=mul(J,J)
    for sig in product((0,2),repeat=6):
        y,z=sig[:3],sig[3:]
        X=[add((u,E),(v,J)) for u,v in zip(y,z)]
        D=[add((int(u!=0),F),(int(v!=0),K)) for u,v in zip(y,z)]
        Z=add(*[(1,embed(x,t)) for x,t in zip(X,T)])
        D0=add(*[(int(v!=0),mul(emb,emb))
              for s,vals in ((E,y),(J,z)) for t,v in zip(T,vals)
              for emb in [embed(s,t)]])
        full=add((1,mul(mul(Z,Z),Z)),(-1,mul(D0,Z)),(-1,mul(Z,D0)))
        virt=[]
        for a,b,c in product(range(3),repeat=3):
            Tprod=mul(mul(T[a],list(zip(*T[b]))),T[c])
            W=p3(X,D,a,b,c)
            # Only the upper-right block has this channel order.
            for j in (1,2):
                W[j][0]=W[0][j]
            virt.append((1,embed(W,Tprod)))
        assert full==add(*virt)
        stats['tensor_checks']+=1
        # Using D formed from total noise coherence and including
        # same-address cross-terms in the variance is wrong.
        badD=add(*[(1,mul(A,A)) for s,vals in ((E,y),(J,z))
            for A in [add(*[(int(v!=0),embed(s,t)) for v,t in zip(vals,T)])]])
        stats['reject_joint_variance']+=badD!=D0

def main():
    stats=Counter()
    check_words(stats);check_tensor(stats)
    assert stats['reject_zero_drift']>0 and stats['reject_omit_mixed']>0
    assert stats['reject_joint_variance']>0
    print(json.dumps(dict(stats),sort_keys=True))

if __name__=='__main__':main()
