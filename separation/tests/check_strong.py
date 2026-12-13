"""Finite checks for the Jackson prior and the power-two logarithmic loss.

All central identities and all scale comparisons below use integers or exact
fractions. The trigonometric grid is checked separately by direct summation.
The small cube checks use deliberately narrow bins so that the projection
correction is nontrivial. These finite checks do not certify asymptotics.
"""
from collections import defaultdict, deque
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction as F
from math import cos, floor, fsum, isqrt, log, pi, sin
import json


def had(i, j):
    return 1 if (i & j).bit_count() % 2 == 0 else -1


def ceil(x):
    return -(-x.numerator // x.denominator)


def jackson():
    moment_checks = 0
    wrong_frequency = 0
    gaps = []
    for L in [4, 5, 7, 10, 16, 31, 32, 64, 101, 128]:
        M = 100*L
        # Coefficients of F^2 in the exponential basis with index 2j.
        c = {i: L-abs(i) for i in range(1-L, L)}
        prod = defaultdict(int)
        for i, a in c.items():
            for j, b in c.items():
                prod[i+j] += a*b
        A = F(2*L*L+1, 3*L)
        assert F(prod[0], L*L) == A
        assert sum(prod.values()) == L**4
        assert F(prod[0]-prod[1], 2*prod[0]*256) == 1/(512*L*A)
        assert 1/(512*L*A) <= F(3,1024*L*L)
        for j in range(1+L//2):
            # Every product with sin^(2j) has frequency shift in [-j,j].
            for r in prod:
                assert 0 < 3*L+r-j <= 3*L+r+j < M
            moment_checks += 1
        # Old modulation at 4Lt would hit frequency two for this kernel.
        wrong_frequency += int(prod[2-2*L] != 0)
        theta = [sin((h+.5)*pi/M)/16 for h in range(M)]
        base = [((sin(L*t)/sin(t))**2/L)**2/(float(A)*M)
                for t in ((h+.5)*pi/M for h in range(M))]
        vals = []
        for s in [1,-1]:
            p = [v*(1+s*cos(6*L*(h+.5)*pi/M)) for h,v in enumerate(base)]
            assert abs(fsum(p)-1) < 1e-11
            assert min(p) >= 0 and min(theta) >= 1/(16*M)
            assert abs(fsum(w*x*x for w,x in zip(p,theta))-float(1/(512*L*A))) < 1e-14
            vals.append(fsum(w*x for w,x in zip(p,theta)))
        gap = (vals[1]-vals[0])*L
        assert gap >= 1e-4
        gaps.append(gap)
    return dict(jackson_cases=len(gaps),lowest_scaled_gap=min(gaps),
                exact_even_moment_checks=moment_checks,
                old_frequency_rejected=wrong_frequency)


def quantization():
    # Reference mass proportional to exp(-128|j|). The truncated entropy
    # upper bound is uniform, using exp(1)>5/2 to avoid floating-point tails.
    t = F(2,5)**128
    assert 2*t/(1-t)+256*t**4/(1-t**4) < F(1,10**40)
    cases = nontrivial = total = 0
    for m in [4,8,16]:
        # Quantize H z directly to avoid irrational endpoints when m=8.
        width = {4:5, 8:9, 16:13}[m]
        n = 1 << m
        matrix = [[had(i,j) for j in range(m)] for i in range(m)]
        def vector(mask):
            return [2*((mask >> j)&1)-1 for j in range(m)]
        def apply(v):
            return [sum(a*b for a,b in zip(row,v)) for row in matrix]
        bins = defaultdict(list)
        for mask in range(n):
            bin_key = tuple((2*x+width)//(2*width) for x in apply(vector(mask)))
            bins[bin_key].append(mask)
        fiber = max(bins.values(), key=len)
        mind = [m+1]*n
        closest = [-1]*n
        todo = deque(fiber)
        for u in fiber:
            mind[u] = 0
            closest[u] = u
        while todo:
            u = todo.popleft()
            for j in range(m):
                v = u^(1 << j)
                if mind[u]+1 < mind[v]:
                    mind[v] = mind[u]+1
                    closest[v] = closest[u]
                    todo.append(v)
        # McDiarmid's mean-distance consequence checked by enumeration.
        assert 2*(sum(mind)/n)**2 <= m*log(n/len(fiber))+1e-12
        for mask in range(n):
            opp = mask^(n-1)
            x,y,z = map(vector, [closest[mask],closest[opp],mask])
            zz = [(a-b)//2 for a,b in zip(x,y)]
            assert max(map(abs,zz)) <= 1
            assert 2*max(map(abs,apply(zz))) <= width
            assert sum((a-b)**2 for a,b in zip(zz,z)) <= 2*(mind[mask]+mind[opp])
            nontrivial += int(zz != z)
            total += 1
        cases += 1
    assert nontrivial > 0
    return dict(cubes=cases,cube_points=total,changed_points=nontrivial)


def scales():
    count = 0
    for j in [400, 512, 768, 1024]:
        for pad in (0, 1, 7, 15):
            N = (1 << (5*j))+pad
            with localcontext() as ctx:
                ctx.prec = 80
                L = int((40*Decimal(N).ln()).to_integral_value(rounding=ROUND_CEILING))
            n = N//16
            ell = F(L,40)
            for eta in (F(1,2**j), F(1,2**(j//2)), F(1,L), F(1,isqrt(ceil(ell))+1)):
                rho = 16*n*(1+eta)/N-1
                assert eta/2 <= rho <= eta
                b, alpha = (1+rho)/n, rho/(1+rho)
                cutoff = rho**4*n/(10**40*L)
                m = 1 << (floor(cutoff).bit_length()-1)
                assert m <= cutoff < 2*m
                T, r = floor(1/(8*rho)), 10**14*L**2
                g, J = floor(alpha*n/(m*r)), floor(alpha*n/m)
                D = ceil(alpha*n-m*J)
                E = n-2*m*J-D
                assert b*E >= F(3,4) and 2*T*m*r*g <= n
                assert (2*T-1)*m*r*g <= 1/b <= n-m*r*g
                assert 0 <= 1-b*(E+m*J) < b
                assert 1-b*(E+m*J) <= D*b
                assert b*m*r*g >= rho/2 and b*m*J >= rho/2
                delta2 = 10**6*rho**2/m
                assert delta2 < F(1,100) and E*delta2/32 > 6*ell
                assert 9*E**2*delta2/16 > 32**2*J**2*m
                lam2 = F(L,16)
                # Bernstein at threshold 1/2 after removing one latent.
                var = 3*lam2/(1024*L**2)
                max_abs = F(isqrt(L)+1,64*isqrt(m))
                assert 1/(8*(var+max_abs/6)) >= 500*L
                assert 8*ell/(r*lam2) <= F(1,10**12*L**2)
                assert lam2/m <= F(1,256)
                # Binary coefficient includes the final factor 1/2.
                coeff2 = (b**2*g*r*J*m/16)**2 * m*lam2
                assert N*coeff2/(4*10**4*L)**2 > 100
                noise_var = (b**2*g/16)**2*(2*T-1)*m*r*E
                assert N*noise_var < F(1,10**8)
                # One possible explicit small constant for the test budget.
                Q = floor(m*m/(10**14*rho**3))
                assert 700*Q*lam2/m*(8*delta2/T) <= F(L,8)
                assert Q > eta**5*N**2/(10**100*L**2)
                count += 1
    return count


if __name__ == "__main__":
    print(json.dumps(dict(**jackson(), **quantization(), scale_checks=scales()),
                     sort_keys=True))
