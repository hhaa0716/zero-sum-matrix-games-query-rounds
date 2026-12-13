"""Exact finite checks for pilot-en.tex. No concentration claim is tested by enumeration."""
from fractions import Fraction as F
from itertools import product


def check_blocks():
    checked = 0
    for m, nu, rho in product((1024, 1536, 2048, 3072, 4096),
                              (F(1, 8), F(1, 16), F(1, 32)),
                              (F(1, 32), F(1, 64), F(1, 128))):
        n = m**2
        ell = 1 - 2 * nu
        assert int(ell*n) % 4 == 0 and int(rho*n) % 2 == 0
        q = F(1, 2)
        d = 4 / (ell * m)
        assert 0 < 1 / ell - d < 1 / ell + d < 2
        # Group weights sum to one. The column where both signs cancel has mean 1/n.
        UZ = rho / (nu*n)
        VZ = (rho - 1 + nu) / (nu*n)
        assert nu*n*UZ == (1-nu) + nu*n*VZ == rho
        assert (1-rho)*n*UZ + rho*n*VZ == rho
        assert rho*n*F(1,n) == rho
        assert rho*n*F(1,m) == rho*m
        # Every pair has the same sign. Retain the first when positive,
        # the second when negative, and on W,Z choose exactly half.
        # This deterministic mask is only a witness for the algebra.
        plus, minus = F(1,2*m)+F(1,n), -F(1,2*m)+F(1,n)
        assert all(abs(m*a) <= 1 for a in (UZ,VZ,plus,minus,F(1,m)))
        assert (ell*n/4/q)*(plus*(1/ell-d)+minus*(1/ell+d)) == -1
        Gy = (ell*n/4/q)*(plus+minus)/ell
        assert Gy == 1
        delta = F(2,m)
        assert ell*((1+delta)/ell) - nu*delta/nu == 1
        residual = 1 + delta*(Gy-m)
        assert residual == -1+delta < 0
        penalty = F(1, 2)*delta**2*(1/ell+1/nu)
        assert penalty == F(2,n)*(1/ell+1/nu) < rho/2
        true_signed = delta * rho * (m-1)
        # Reintroducing a correct column slack blocks the false comparison.
        assert penalty + true_signed > rho
        for eta in (F(0), rho/16, rho/8):
            # Worst allowable extra W mean after changing floor(sqrt(n)/64) entries.
            k = m//64
            signed_bound = delta * (eta*m + 2*m*k/(nu*n))
            assert signed_bound == 2*eta + 4*k/(nu*n)
            assert penalty + signed_bound < 3*rho/4
            checked += 1
    return checked


def check_moments():
    # Symmetric difference of two independent Bernoulli entries.
    checked = 0
    for q, m, sg in product((F(1,2),F(1,4),F(1,8),F(1,16),F(1,32)),(8,16,32,64),(-1,1)):
        c = F(sg,2)+F(1,m)
        dist = [(c*(i-j)/q, (q if i else 1-q)*(q if j else 1-q))
                for i,j in product(range(2), repeat=2)]
        mu = [sum(p*x**k for x,p in dist) for k in range(5)]
        assert mu[0]==1 and mu[1]==mu[3]==0
        assert F(1,16)/q <= mu[2] == 2*c*c*(1-q)/q <= 1/q
        assert mu[4] == 2*c**4*(1-q)/q**3 <= 1/q**3
        for size in (2,4,8,16,32,64,128):
            # Recursion gives moments of the sum before normalization.
            moments=[F(1),F(0),F(0),F(0),F(0)]
            from math import comb
            for _ in range(size):
                moments = [sum(comb(j,h)*moments[j-h]*mu[h] for h in range(j+1))
                           for j in range(5)]
            fourth = moments[4]/size**2
            assert fourth == mu[4]/size + 3*(1-F(1,size))*mu[2]**2
            if size*q >= 1:
                assert fourth <= 4/q**2
            checked += 1
    return checked


if __name__ == "__main__":
    print("Exact block certificates:", check_blocks())
    print("Exact moment checks:", check_moments())

