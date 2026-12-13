"""Exact finite tests of the conditional map for the one-sided signal estimate."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import re


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def sq(x):
    return dot(x,x)


def tests():
    # Fixed old observation matrix, heavy-side directions, unit-scale d_jk.
    # Residuals have unit covariance in each light coordinate.
    A=((2,-1),(1,3))
    u=((1,2),(-1,1))
    W=tuple(w for w in product((-1,0,1),repeat=4) if any(w))
    bits=tuple(product((-1,1),repeat=4))
    bias=tuple(Q(a,2) for a in (1,-2,3,-4))
    checked,nonzero=0,0
    for d in product((0,Q(1,2),1),repeat=4):
        def matrix(x):
            return tuple(sum(A[h][j]*d[2*j+k]*dot(x[2*j:2*j+2],u[k])
                             for j in range(2))
                         for h in range(2) for k in range(2))
        samples=[matrix(z) for z in bits]
        assert all(sum(v)==0 for v in zip(*samples))
        trace=Q(sum(sq(z) for z in samples),len(samples))
        true_trace=sum(A[h][j]**2*d[2*j+k]**2*sq(u[k])
                       for h,j,k in product(range(2),repeat=3))
        assert true_trace==trace
        # Mean contribution is measured before the residual estimate.
        assert sq(matrix(bias))<=sum(map(sq,A))*sq(bias)*sum(map(sq,u))
        for w in W:
            T=tuple(sum(w[2*h+k]*A[h][j] for h in range(2))
                    for j,k in product(range(2),repeat=2))
            variance=Q(sum(dot(w,z)**2 for z in samples),len(samples))
            exact=sum(sq(tuple(sum(T[2*j+k]*d[2*j+k]*u[k][r]
                                   for k in range(2)) for r in range(2)))
                      for j in range(2))
            assert variance==exact<=sum(map(sq,u))*sq(T)
            # Coordinates within each column are coupled across heavy outputs.
            wrong=sum(w[2*h+k]**2*A[h][j]**2*d[2*j+k]**2*sq(u[k])
                      for h,j,k in product(range(2),repeat=3))
            nonzero+=variance!=wrong
            checked+=1
    assert nonzero>0
    print("conditional maps:",81,"direction tests:",checked,
          "incorrect independence fails:",nonzero)


def scales():
    for eps in (Q(0),Q(1,2)):
        # Affine exponents in R; proving the two endpoints covers 0<=eps<=1/2.
        p=-6-eps
        b=1+p/2
        rho=p/2-1
        assert b+rho==p and 1+rho==p/2
        assert 1+max(b,rho)<=0                  # light-light
        assert 4+1+p <= 3+p/2                  # switching X to A
        assert 1+1+rho/2<=0                    # mean
        assert 1+rho<=0                        # centered trace
        assert 4+Q(1,2)+(p+rho)/2<=3+p/2       # two-sided
        assert 2+1+p > rho                     # full Y Frobenius alone fails
    print("affine exponents for eta in [0,1/2]: OK")


if __name__=="__main__":
    tests()
    scales()

