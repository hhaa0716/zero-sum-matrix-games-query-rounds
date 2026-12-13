"""C.3 finite rational checks for the midpoint bound and quartic cutoff.

The first check covers every fresh-read policy (including early stopping)
on a 2 by 2 board. Tests are at a small scale and do not certify asymptotics.
The second check uses synthetic signed interpolation at a larger row size
so that truncation, not only polynomial matching, affects the answer.
"""
from fractions import Fraction as F
from itertools import product
from math import prod,comb
from functools import lru_cache
import json


def require(p):
    if not p:
        raise ValueError("arithmetic regression")


r = F(1,8)
theta = F(1,8)
n = 2
states = tuple(product((-1,0,1),repeat=n*n))
marks = tuple(product((0,1),repeat=n))


@lru_cache(None)
def cylinder(s, v):
    weights = tuple(theta**sum(a)*(1-theta)**(n-sum(a))*prod(
        (1 + x*v[k//n]*(a[k%n]-theta)/(1-theta))/2
        for k,x in enumerate(s) if x) for a in marks)
    p=sum(weights)
    w=tuple(sum(t*a[j] for t,a in zip(weights,marks))/p for j in range(n))
    return p,w


def verify(b,c,d):
    # Row zero is varied. Row one, with signal d, is fixed.
    m=(b+c)/2
    def datum(s):
        def at(x):
            return cylinder(s,(x,d))
        pb,_ = at(b)
        pc,_ = at(c)
        pm,w = at(m)
        p0,u = at(F(0))
        slopes = [s[j]*(u[j]-theta)/(1-theta) for j in range(n)]
        for x in (b,c,m):
            require(p0*prod(1+x*a for a in slopes)==at(x)[0])
        A=sum(a*a for a in slopes)
        h=(b-c)**2*A
        # Squared comparisons avoid floating-point square roots.
        require(pb*pc >= pm**2*max(F(0),1-h)**2)
        B=pb+pc-2*pm+2*h*pm
        require(B>=0 and pb<=2*pc+2*B)
        potential=sum((v-theta)**2/(v+theta) for v in w)
        location=sum(x!=0 for x in s[:n])
        total=location*m**2+sum(x!=0 for x in s[n:])*d**2
        require(A<=32*potential+32*r**2*n*theta**2)
        return pb,pc,pm,potential,location,total
    D={s:datum(s) for s in states}
    def branches(s):
        for k,x in enumerate(s):
            if not x:
                yield k, s[:k]+(1,)+s[k+1:], s[:k]+(-1,)+s[k+1:]
    for s in states:
        pb,pc,pm,phi,_,_=D[s]
        for k,u,v in branches(s):
            require(D[u][2]+D[v][2]==pm)
            require(sum(D[x][2]*D[x][3] for x in (u,v))<=
                    pm*(phi+16*theta*(d if k>=n else m)**2))
    caps=sorted({p[5] for p in D.values()})
    for H in caps:
        # At each prefix maximize the violation, allowing every next cell
        # consistent with the midpoint budget on both subtrees.
        @lru_cache(None)
        def worst(s):
            pb,pc,_,_,reads,charge=D[s]
            require(charge<=H)
            ma=reads*(pb-2*pc)
            for _,u,v in branches(s):
                if D[u][5]<=H and D[v][5]<=H:
                    ma=max(ma,worst(u)+worst(v))
            return ma
        require(worst((0,)*4)<=4*n*(b-c)**2*(512*theta*H+32*r**2*n*theta**2))
    return len(caps)


def cutoff():
    n0=m=5
    L=m+8
    # Even/odd binomial laws at L+2 points match through degree L.
    pts=[r*(F(j,L+1)-F(1,2)) for j in range(L+2)]
    def expect(side,f):
        return sum(F(comb(L+1,j),2**L)*f(pts[j]) for j in range(side,L+2,2))
    for k in range(L+1):
        require(expect(0,lambda x:x**k)==expect(1,lambda x:x**k))
    require(expect(0,lambda x:x**(L+1))!=expect(1,lambda x:x**(L+1)))
    H=n0*r**2
    cases=nonzero=0
    for h in (0,H/2,4*H/5,7*H/8,15*H/16,H):
        for signs in product((-1,1),repeat=m):
            def like(x):
                return prod(1+x*y/3 for y in signs)
            def weight(x):
                return 1-(h+m*x*x)/H
            def analytic(x):
                return like(x)*weight(x)**4
            def clipped(x):
                return like(x)*max(0,weight(x))**4
            # Clipping can change the expectation, even when the entire
            # proxy cancels exactly. The clipping charge controls the change.
            require(expect(0,analytic)==expect(1,analytic))
            err=abs(expect(0,clipped)-expect(1,clipped))
            nonzero+=err>0
            # At an actual node |x|<=r/2, so we can even use (nr^2/4H)^4.
            require(err<=(n0*r**2/(4*H))**4*(expect(0,like)+expect(1,like)))
            cases+=1
    require(0<nonzero<cases)
    return dict(cases=cases,nonzero=nonzero,degree=L)


if __name__=="__main__":
    caps=[verify(*v) for v in product((-r/2,F(0),r/2),repeat=3)]
    print(json.dumps(dict(prefix_checks=len(caps)*len(states),common_caps=sum(caps),
                          cutoff=cutoff(),result="PASS"),sort_keys=True))

