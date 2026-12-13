"""Independent finite checks for the imposed-cap hidden-slot reduction.

Run with Python 3. All saddle checks use rational arithmetic. Scale checks
use rational upper and lower bounds on log N from the chosen integral L.
The script does not certify the asymptotic probability estimates.
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext, ROUND_CEILING
from itertools import product
from math import floor
import json


def ceil(x):
    return -(-x.numerator // x.denominator)


def had(i, j):
    return 1 if (i & j).bit_count() % 2 == 0 else -1


def binary_blocks():
    count = 0
    for v in range(-8, 9):
        # Signed entry v/8 corresponds to 8+v ones in each row and column.
        a = [[int((j-i) % 16 < 8+v) for j in range(16)] for i in range(16)]
        for line in list(a)+list(zip(*a)):
            assert F(sum(line), 16) == (1+F(v, 8))/2
            count += 1
    return count


def optimize(values, copies, mass, maximize=False):
    """Cap one per logical copy and total mass 'mass' before normalization."""
    left, out = mass, F(0)
    for v, n in sorted(zip(values, copies), reverse=maximize):
        q = min(n, left)
        out += q*v
        left -= q
    assert left == 0
    return out


def check_saddles():
    m, T = 4, 2
    trials = neutral = ties = rejected = unbounded = 0
    # These are exact small logical games, including fractional tails.
    for n, deficit in [(80, F(8)), (94, F(21,2)), (91, F(49,4)), (90, F(10))]:
        mass = n-deficit
        g = J = floor(deficit/m)
        D = ceil(deficit-m*J)
        E = n-2*m*J-D
        residual = mass-E-m*J
        fill_rows = n-2*T*m*g
        assert 0 <= residual < 1 and residual <= D
        assert 0 <= mass-(2*T-1)*m*g <= fill_rows
        # The physical cap is one sixteenth of the logical cap.
        for pad in range(16):
            N = 16*n+pad
            eta = F(N,16)/mass-1
            assert 16*(1+eta)/N == 1/mass
            assert 16*n*(1+eta)/N >= 1
            # Zero extra rows and one extra columns on original rows are weakly
            # dominated. Filling their intersection with zero is admissible.
            assert 0 <= eta <= 1
        for hidden in product(range(2*T), repeat=m):
            signs = [1 if z % 2 else -1 for z in hidden]
            signal = [sum(had(i,j)*signs[i] for i in range(m)) for j in range(m)]
            chosen = [1 if s >= 0 else -1 for s in signal]
            ties += int(0 in signal)
            columns = [(j, s) for j in range(m) for s in (-1, 1)]
            y = [1]*E+[J*int(s == chosen[j]) for j,s in columns]+[residual]
            mc = [1]*E+[J]*(2*m)+[D]
            assert sum(y) == mass and sum(mc) == n
            matrix, x, mr = [], [], []
            for i in range(m):
                for z in range(2*T):
                    high = z != hidden[i]
                    tau = 1 if z % 2 else -1
                    # Vary the realized external sign totals across slots.
                    ones = 3*E//4 + ((i+z) % 3)-1
                    ext = [(1 if (r+i+z) % E < ones else -1)
                           * (1 if high else -1) for r in range(E)]
                    row = [-4+v for v in ext]+[
                              tau*s*had(i,j) for j,s in columns]+[0]
                    matrix.append(row)
                    x.append(g if high else 0)
                    mr.append(g)
            matrix.append([-4]*E+[0]*(2*m+1))
            x.append(mass-sum(x))
            mr.append(fill_rows)
            assert sum(x) == mass and sum(mr) == n
            assert all(0 <= u <= v for u,v in zip(x,mr))
            assert all(0 <= u <= v for u,v in zip(y,mc))
            rv = [sum(v*w for v,w in zip(row,y)) for row in matrix]
            cv = [sum(v*w for v,w in zip(col,x)) for col in zip(*matrix)]
            assert cv[E:-1] == [-g*s*signal[j] for j,s in columns]
            signed = sum(v*w for v,w in zip(x,rv))
            assert signed == sum(v*w for v,w in zip(y,cv))
            assert signed == optimize(rv,mr,mass,True)
            assert signed == optimize(cv,mc,mass,False)
            core = sum(v*w for v,w in zip(y[E:],cv[E:]))
            assert core == -g*J*sum(map(abs,signal))
            # Reversing the sign choice loses optimality. Dropping caps is
            # deliberately a negative control, not an asserted extension.
            rejected += int(core < -core)
            unbounded += int(max(rv)*mass > signed or min(cv)*mass < signed)
            neutral += int(residual > 0)
            trials += 1
    assert rejected == unbounded == trials and neutral > 0 and ties > 0
    return dict(saddles=trials, fractional_neutral=neutral, tied_projections=ties,
                wrong_sign_rejected=rejected, removing_caps_rejected=unbounded)


def check_scales():
    trials = 0
    for z in (400, 512, 768, 1024):
        for pad in (0, 1, 7, 15):
            N = 2**(5*z)+pad
            with localcontext() as ctx:
                ctx.prec = 80
                L = int((40*Decimal(N).ln()).to_integral_value(rounding=ROUND_CEILING))
            lo, hi = F(L-1, 40), F(L, 40)
            n = N//16
            for original in (F(1,2**z), F(1,2**(z//2)), F(1,L), 1/hi):
                eta = 16*n*(1+original)/N-1
                assert original/2 <= eta <= original
                b, alpha = (1+eta)/n, eta/(1+eta)
                cutoff = eta**4*n/(10**40*L**3)
                m = 1 << (floor(cutoff).bit_length()-1)
                assert m <= cutoff < 2*m
                T, r = floor(1/(8*eta)), 10**14*L**4
                g, J = floor(alpha*n/(m*r)), floor(alpha*n/m)
                D = ceil(alpha*n-m*J)
                E = n-2*m*J-D
                assert b*E >= F(3,4) and 2*T*m*r*g <= n
                assert (2*T-1)*m*r*g <= 1/b <= n-m*r*g
                assert 0 <= 1-b*(E+m*J) < b
                assert 1-b*(E+m*J) <= D*b
                assert b*m*r*g >= eta/2 and b*m*J >= eta/2
                dl, du = 10**4*eta**2*lo/m, 10**4*eta**2*hi/m
                assert du < F(1,100)
                assert E*dl/8 > 5*hi
                # Row advantage of the observed external mean versus the
                # largest possible signed Walsh correction on the good event.
                assert E**2*dl/4 > 16*J**2*m*hi
                lam2 = F(1,16*L)
                assert 8*hi/(r*lam2) <= F(1,10**12*L**2)
                # Normalized binary value coefficient squared and sign noise.
                coeff2 = (b**2*g*r*J*m/16)**2 * m*lam2
                assert N*coeff2/(4*10**4*L)**2 > 100
                noise_var = (b**2*g/16)**2*(2*T-1)*m*r*E
                assert N*noise_var < F(1,10**8)
                # One possible explicit small constant for the test budget.
                Q = floor(L*m*m/(10**12*eta**3))
                assert 700*Q*lam2/m*(8*du/T) <= F(L,8)
                assert Q > original**5*N**2/(10**100*L**5)
                trials += 1
    return trials


if __name__ == "__main__":
    print(json.dumps(dict(binary_lines=binary_blocks(),**check_saddles(),
                          scale_checks=check_scales()),sort_keys=True))
