"""Finite rational checks for weights-en.tex."""
from fractions import Fraction as F
from random import Random
from math import comb


def check_family():
    count = 0
    for m in range(2, 258, 2):
        n = m*m
        a, lam = F(1,4), F(1,m)
        x = (2*a/(2*a+lam),lam/(2*a+lam),F(0))
        y = ((a+lam)/(2*a+lam),a/(2*a+lam))
        assert sum(x)==sum(y)==1
        v = a*x[0]+2*a*x[1]
        assert v==(a+lam)*x[0]==a+lam*y[1]==2*a*y[0]
        assert v-a==a*lam/(2*a+lam)
        # Mass on each row or column is uniform within its group.
        norm_x2 = x[0]**2/(1-F(1,2*n)) + 4*n*x[1]**2
        norm_y2 = 2*(y[0]**2+y[1]**2)
        inactive_weighted_slack2 = F(1,4)*(2*v)**2
        assert max(norm_x2,norm_y2,inactive_weighted_slack2)<25
        assert inactive_weighted_slack2*n >= a*a*n
        if m<=64:
            assert comb(n//2,n//4)*(n//2+1)>=2**(n//2)
        count+=1
    return count


def check_identity():
    rng = Random(314159)
    cnt=0
    for n in (2,3,4,5,7,8,13,16):
        def vec():
            return [F(rng.randrange(-10,11),11) for _ in range(n)]
        def weight():
            return [F(1,rng.choice((1,3,7,n,n*n))) for _ in range(n)]
        def dot(x,y):
            return sum(a*b for a,b in zip(x,y))/n
        def sub(x,y):
            return [a-b for a,b in zip(x,y)]
        def mv(A,y):
            return [dot(row,y)*n for row in A]
        def trans(A):
            return list(zip(*A))
        def normed(y,w):
            return [a/dot(y,w) for a in y]
        for _ in range(32):
            d,e=weight(),weight()
            x=normed(weight(),d)
            y=weight()
            wt=weight()
            u=normed(wt,e)
            w=sub(y,u)
            t,v=vec()[:2]
            G,R=[vec() for _ in range(n)],[vec() for _ in range(n)]
            M=[[a+b for a,b in zip(g,r)] for g,r in zip(G,R)]
            bstar=sub(mv(trans(M),x),[v*ej for ej in e])
            b=weight()
            r=[a+c-t*dj for a,c,dj in zip(mv(G,u),mv(R,y),d)]
            lhs=dot(x,r)
            rhs=v-t+dot(bstar,y)-dot(b,w)+dot(sub(mv(trans(R),x),sub(bstar,b)),w)
            assert lhs==rhs
            cnt+=1
    return cnt


if __name__=="__main__":
    print("Exact weight examples:",check_family())
    print("Exact certificate identities:",check_identity())

def check_heavy():
    # A heavy atom on each side, plus an equilibrium with a genuinely diffuse tail.
    count = 0
    for n in range(2, 1026):
        # A = diag(1, (J + I)/2). The reference gives 1/2 to the isolated
        # first action, and shares the rest equally among the n-1 others.
        v0 = F(1,2) + F(1,2*(n-1))
        atom = v0/(1+v0)
        tail = (1-atom)/(n-1)
        assert atom == ((n-1)*tail+tail)/2
        assert F(1,3) < atom <= F(1,2)
        assert 2*atom**2+2*(1-atom)**2 <= 2
        assert n*atom**2 >= n*F(1,9)
        for L in (2,4,8,16,32):
            h = int(n>2*L*L)
            assert 2*h*n*L*L<=2*n*n
        count += 1
    return count


if __name__=="__main__":
    print("Exact heavy-atom checks:",check_heavy())

