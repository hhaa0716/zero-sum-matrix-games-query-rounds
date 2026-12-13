"""Theorem 8, exact finite checks of the two-list certificate and mean width.

Two 2-action learners use the previous reward vectors, not a known optimum.
The checks do not assume a regret theorem. They test the reduction from a
pathwise regret bound to the expected width and Markov estimate.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import json

bits = (0, 1)
J = 8
T = 2
s = F(3, 4)


def check(p):
    if not p:
        raise ValueError("certificate failure")


def expectation(x, v):
    return (1-x)*v[0]+x*v[1]


def payoff(x, rows):
    return tuple(expectation(x, col) for col in zip(*rows))


def probabilities(rows):
    # Candidates for the row mixture at the two endpoints and payoff crossing.
    z0, z1 = (b-a for a,b in rows)
    pts = [F(0), F(1)]
    if z0 != z1 and z0*z1 < 0:
        pts.append(z0/(z0-z1))
    return pts


@lru_cache(None)
def certificate(A, I, K):
    B = tuple(zip(*A))
    vC = max(min(payoff(x, A)[j] for j in K) for x in probabilities(A))
    vR = min(max(payoff(y, B)[i] for i in I) for y in probabilities(B))
    # Recover mixtures for the dual problems on the two lists. When every
    # draw names one label its dual weights are concentrated on that label.
    valR, x = max((min(payoff(x, A)), x) for x in
                  ([F(I[0])] if len(I)==1 else probabilities(A)))
    valC, y = min((max(payoff(y, B)), y) for y in
                  ([F(K[0])] if len(K)==1 else probabilities(B)))
    check(valR == vR <= vC == valC)
    return x, y, vR, vC


def run(A0,coupled):
    A = tuple(tuple(F(int(J*v), J) for v in row) for row in A0)
    B = tuple(zip(*A))
    v0 = certificate(A0,bits,bits)[2]
    width = loss = good = mass = F(0)
    paths = repeated = 0

    def walk(I=(), K=(), wt=F(1), row=F(0), col=F(0), x=F(1,3), y=F(2,3)):
        nonlocal width, loss, good, mass, paths, repeated
        if len(I)==T:
            r,c,lo,hi = certificate(A, tuple(sorted(set(I))), tuple(sorted(set(K))))
            rb = min(payoff(r,A0))
            cb = max(payoff(c,tuple(zip(*A0))))
            check(lo-F(1,J)<=rb<=v0<=cb<=hi+F(1,J))
            if hi-lo<=s/2:
                good+=wt
                check(cb-rb<s and abs((hi+lo)/2-v0)<s/2)
            mass += wt
            paths += 1
            repeated += len(set(I))<T or len(set(K))<T
            width += wt*(hi-lo)
            loss += wt*((hi*T-row)+((1-lo)*T-col))
            return
        local = F(0)
        for i,j in product(bits,repeat=2):
            q = (x if i else 1-x)*(y if j else 1-y)
            if coupled:
                # Alternate coupling preserves both marginals exactly.
                q += (1 if i==j else -1)*x*y*(1-x)*(1-y)
                check(q>0)
            rr = expectation(x,B[j])
            cc = 1-expectation(y,A[i])
            local += q*(rr+cc)
            # Each update sees only that learner's own reward vector.
            x1 = (1+B[j][1])/(2+sum(B[j]))
            y1 = (2-A[i][1])/(4-sum(A[i]))
            walk(I+(i,),K+(j,),wt*q,row+rr,col+cc,x1,y1)
        check(local==1)
    walk()
    check(mass==1 and T*width==loss and 1-good<=2*width/s)
    return paths,repeated,good<1


if __name__=="__main__":
    rows = [run((vs[:2],vs[2:]),coupled) for coupled in (False,True)
            for vs in product((F(0),F(1,3),F(1)),repeat=4)]
    paths, repeated, nonzero = map(sum,zip(*rows))
    check(0<nonzero<len(rows))
    print(json.dumps(dict(games=len(rows)//2,couplings=2,paths=paths,repeated_labels=repeated,
                          cases_with_positive_tail=nonzero,result="PASS"),sort_keys=True))

