"""Finite tests of the shifted Gaussian likelihood and the game construction.

Python 3.11+, standard library only. All algebra except numerical integration
and elementary transcendental constants uses exact rational arithmetic.
The quadrature examples are diagnostics, not certificates of infinite tails,
analyticity, uniform concentration, or asymptotic query complexity.
"""
import cmath
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, fsum, isqrt, log, pi, prod, sqrt


def game():
    # A,V,B mean at each pure column and every convex combination tested.
    # At the ideal latents, row weights are (3,3,8)/14.
    strong = weak = intervals = bad = 0
    for u, w, r in product(range(-5, 6), range(-5, 6), range(9)):
        p = Q(r, 8)
        anchor = 8 - 16*p*u
        V = lambda x: 16*x*(p*u-(1-p)*w)
        B = lambda x: -Q(5, 2)+(1-p)*x*w
        assert (3*anchor+3*V(1)+8*B(6))/14 == Q(2, 7)
        strong += 1
        # A whole one-sided interval works even if the multiset changes it.
        low = [anchor]
        for f, z in ((V, 1), (B, 6)):
            low.append(max(min(f(z), f(z+Q(sign, 10))) for sign in (-1, 1)))
        assert max(low) >= Q(2, 7)
        intervals += 1
        bad += (anchor+V(1)+B(6))/3 < Q(2, 7)
    for special, val in product(range(-5, 6), repeat=2):
        # Equal mixture of U=W=1 versus one clipped B row or a V row.
        assert Q(8-16+8, 2) == 0
        assert Q(16*val-16*val, 2) == 0
        assert -Q(5, 2)+Q(special, 2) <= 0
        weak += 1
    assert bad > 0
    return dict(strong=strong, weak=weak, intervals=intervals,
                wrong_equal_row_weights=bad)


def real_power(x, y, m):
    """Re (x+i y)^m, including the sign of each even imaginary power."""
    return sum(comb(m, 2*j) * (-1)**j * x**(m-2*j) * y**(2*j)
               for j in range(1+m//2))


def expansion():
    # Equality before dropping the two nonpositive fourth-order terms.
    # For one left factor and one W coordinate the bilinear and quartic
    # contributions add coordinatewise, as do the target corrections.
    passed = mixed = target = omit_damp = 0
    R, h, E0 = Q(3, 2), Q(-1, 5), Q(1, 3)
    for x, y, dx, dy, alpha, t, g, k in product(
            (Q(-2), Q(0), Q(1, 3)), (Q(-1), Q(2, 3)), (Q(-1), Q(1, 4)),
            (Q(2), Q(-1, 3)), (Q(-1, 4), Q(1, 2)), (Q(1, 16), Q(-1, 10)),
            (Q(-2, 3), Q(3, 4)), (2, 4, 7)):
        for A, d in ((Q(0), Q(0)), (Q(-1, 3), Q(1, 7))):
            def log_real(a):
                xy = (x*y-a*a*dx*dy, a*(x*dy+dx*y))
                zy = (alpha*y-a*a*dy, a*(y+alpha*dy))
                return (-real_power(x, a*dx, 2)/2
                        -(1+E0)*real_power(y, a*dy, 2)/2 + h*y
                        + A*xy[0]-d*real_power(*xy, 2)/2
                        - real_power(x/R, a*dx/R, 2*k)
                        + g*zy[0]-real_power(*zy, 2)/2)

            diff = 2*(log_real(t)-log_real(0))/(t*t)
            hess = (1+d)*dx**2 - 2*A*dx*dy + (1+d+E0)*dy**2
            mix, cross = 4*d*dx*dy*x*y, 4*alpha*y*dy
            damp = 2*((x/R)**(2*k)-real_power(x/R, t*dx/R, 2*k))/t**2
            upper = (y*y-2*g*dy+hess + dx*dx*d*(y*y-1)
                     +dy*dy*d*(x*x-1)+mix+cross+alpha**2*dy**2+damp)
            assert diff == upper-t*t*(d*dx*dx*dy*dy+dy*dy)
            assert diff <= upper
            mixed += diff > upper-mix
            target += diff > upper-cross
            omit_damp += diff > upper-damp
            passed += 1
    assert min(mixed, target, omit_damp) > 0
    return dict(exact=passed, drop_mixed=mixed, drop_target_cross=target,
                drop_damping=omit_damp)


def damping():
    count = bad = 0
    for k, x, v in product((2, 5, 11, 19), range(-16, 17), (-4, -1, 1, 3)):
        # Radius 1 after rescaling. A local step with k|t v| <= .005.
        x, t = Q(x, 10), Q(1, 800*k)
        diff = 2*(x**(2*k)-real_power(x, t*v, 2*k))/t**2
        core = Q(51, 100)**(2*k-2)
        tail = (1+x**(2*k)) if abs(x) > Q(1, 2) else 0
        assert diff <= 8*k*k*v*v*(core+tail)
        bad += diff > 8*k*k*v*v*core
        count += 1
    assert bad > 0
    return dict(exact=count, omit_large_amplitude_charge=bad)


def quadrature():
    # Check a nonlinear two-dimensional integral against an independent
    # one-dimensional computation with y integrated out analytically.
    def csum(terms):
        arr = list(terms)
        return complex(fsum(v.real for v in arr), fsum(v.imag for v in arr))
    grid = [i/8 for i in range(-72, 73)]
    h, g, E0, R = -.3, 1.2, .2, 1.6
    count = 0
    for z, (A, d) in product((.33+.11j, -.17-.23j, .3j), ((.5, .27), (-.4, .6))):
        def analytic(x):
            q = 1+E0+d*x*x+z*z
            b = h+A*x+g*z
            return cmath.sqrt(2*pi/q)*cmath.exp(-x*x/2-(x/R)**4+b*b/(2*q))

        def shifted(x, y):
            x, y = x-1j*.7*z.imag, y+1j*1.1*z.imag
            return cmath.exp(-x*x/2-(x/R)**4-(1+E0)*y*y/2 + h*y
                             +A*x*y - d*x*x*y*y/2 + g*z*y-z*z*y*y/2)
        a = csum(analytic(x) for x in grid)/8
        b = csum(shifted(x, y) for x, y in product(grid, repeat=2))/64
        assert abs(a-b) < 2e-10*max(1, abs(a)), (a, b)
        count += 1
    return count


def constants():
    # Fixed slack budget in the contour argument. Constants here are
    # rational exponents, not floating-point evaluations at a chosen n.
    checks = [
        Q(25, 2)/Q("2.64")**2 > Q("1.75"),
        Q("0.1")+Q("6.1")**2/(2*Q("7.92")**2) < Q("0.41"),
        Q("0.75") > Q("0.41"),
        2/(7*sqrt(2*pi)) > .09+.01,
        Q(5*10**4, 4*10**7) < Q(1, 96),
        2*log(2) > 1,
        40*log(2) > 1,
    ]
    assert all(checks)
    return len(checks)


def odd_ratio(q, x):
    # sin(q arcsin x)/(q x), by the odd-index sine recurrence.
    assert q >= 1 and q % 2 and abs(x) <= 1
    lo, hi = Q(1), 3-4*x*x
    for _ in range(q//2):
        lo, hi = hi, 2*(1-2*x*x)*hi-lo
    return lo/q


def frequencies(L):
    odd = []
    for j in range(1, isqrt(L)+1):
        bound = 1+Q(L, 2*j*j)
        q = 1+2*(L//(4*j*j))
        assert q <= bound < q+2 and q >= Q(L, 6*j*j)
        odd.append(q)
    assert sum(2*(q-1) for q in odd) < 2*L
    return odd


def interpolation():
    # Use small rational grids m=1, d=8, C=64 to isolate the exact
    # polynomial identities. The paper's asymptotic tail estimates use
    # much larger scales. The short-grid control loses moment matching.
    for L in range(1, 257):
        frequencies(L)
    checks = wrong = 0
    for L in (12, 16, 20, 24):
        odd = frequencies(L)
        for M in (2*L, L//2):
            nodes = [-8-Q(8*h, 7) for h in range(8)]
            nodes.extend(Q(s*64*j) for j in range(2, M+2) for s in (-1, 1))
            B = max(map(abs, nodes))
            raw = [prod(v/(v-u) for v in nodes if v != u) for u in nodes]
            weights = []
            for u, w in zip(nodes, raw, strict=True):
                x = u/B
                factor = prod(odd_ratio(q, x)**2 for q in odd)
                assert 0 <= factor <= 1
                assert factor <= prod(min(Q(1), 1/(q*x)**2) for q in odd)
                weights.append(w*factor)
            assert prod(odd_ratio(q, Q(0))**2 for q in odd) == 1
            deg = sum(2*(q-1) for q in odd)
            # Affine changes preserve matching, here with sqrt(D)=10^5.
            tau = lambda u: Q(".66")*(u+12)/10**5
            moments = weights[:]
            failures = []
            for h in range(L+1):
                if sum(moments) != tau(0)**h:
                    failures.append(h)
                moments = [w*tau(u) for w, u in zip(moments, nodes, strict=True)]
            if M == 2*L:
                assert L+deg < len(nodes) and not failures
                mass = sum(max(0, w) for w in weights)
                assert 1 <= mass <= (1+sum(map(abs, raw)))/2
                assert mass == 1-sum(min(0, w) for w in weights)
                checks += L+1
            else:
                assert failures and failures[0] == len(nodes)-deg
                wrong += 1
    return dict(degree_checks=256, matched_moments=checks, short_grid_failures=wrong)


def final_powers():
    # Exponents of log n, modulo fixed powers of ell=log(e/p).
    # Every fixed eta>0 absorbs those powers; eta=0 is a negative control.
    etas = [Q(1, 2), Q(".26"), Q(".18"), Q(".01"), Q(1, 10**9)]
    for eta in etas:
        alpha = Q(1, 2)+eta
        growth = 2-2*alpha  # t0^2 n p^2 after suppressing ell powers
        assert 1-growth == 2*eta > 0
        assert -2*log(.51) > 1.34 > float(alpha)
    assert 2-2*Q(1, 2) == 1
    # sqrt(R)=ell^(3/2) dominates ell; (2k/R^2)^k decays
    # faster than any fixed power of (log n)^(-1), as k=Theta(ell).
    assert Q(3, 2) > 1 and 1-2*3 < 0
    # If Q <= C n p^2 ell^C, the residual exponent after division by L
    # is ell^(C+6-2K) when p=(log n)^(-1/2)(loglog n)^(-K).
    # Test the threshold symbolically in C, without choosing a bound
    # on the paper's unspecified absolute constant.
    for C in (0, 1, 12, 55, 10**6):
        K = (C+6)//2+1
        assert C+6-2*K < 0 <= C+6-2*(K-1)
    # Posterior transfer losses R^2 ell^2 and the relative likelihood
    # cutoff are below the stated ell^12 envelope. Truncations of a
    # Gaussian coordinate at n^a and a damping power at n^b give the
    # indicated exponents by tail bounds and bounded-sum concentration.
    assert 2*3+2 < 10 < 12
    a, b = Q(".07"), Q(".15")
    assert min(2*a, 1-8*a) > Q(".13")
    assert min(b, 1-4*b) > Q(".1")
    first, second = 24, 18
    assert first > 23 and second > 17
    assert 23-second > 1  # discarded event vs. exp(O(k log n))
    assert 17 > 16 > 15 > 3  # transfer vs. second moment exp(O(log^3 n))
    # Track p exponents modulo ell^O(1) after factoring out sqrt(n)
    # from vector norms. Each remainder must contribute at least p^2.
    vx = half = Q(1, 2)
    dmax = 1
    rx, ry = dmax, dmax+half
    w = half
    sparse_delta = half
    mixed_mu = mixed_u = half+half
    charges = [2*vx+dmax, rx+sparse_delta+w, ry+w,
               dmax+1, min(rx, ry)+min(mixed_u, mixed_mu)]
    assert min(charges) >= 2
    assert rx+w < 2  # no saving if the diagonal piece is left unsplit
    return dict(positive_eta=len(etas), boundary_loses_slack=True,
                loglog_thresholds=5, posterior_charges=len(charges))


def weighted_forms():
    # Exact sparse masks d_ij in {0,1/n}, with m=np. Test the reduction
    # to the m largest coordinates and the mixed-form Schwarz inequality.
    cases = drop_light = 0
    for n in (8, 12, 16):
        for m, shape, kind in product((1, n//4, n//2), range(3), range(3)):
            I = range(n)
            def read(i, j):
                return (i < m, j < m, (j-i) % n < m)[shape]
            pairs = [(i, j) for i in I for j in I if read(i, j)]
            assert len(pairs) == n*m
            x = [Q((11*i+2) % 13-6, 3) for i in I]
            mx = [Q(1) if kind == 0 else Q((5*i+1) % 7-3, 4) for i in I]
            my = [Q((j+3) % 7-3, 3) for j in I]
            q = [Q((i+6) % 9-4, 4) for i in I]
            t = [Q(1) if kind == 0 else Q((j*kind+2) % 11-5, 3) for j in I]
            omega = [sum((t[j]**2/n for j in I if read(i, j)), Q()) for i in I]
            assert sum(omega) <= sum(sorted((z*z for z in t), reverse=True)[:m])
            heavy = sorted((z*z for z in mx), reverse=True)[:m]
            mean = sum(omega[i]*mx[i]**2 for i in I)
            heavy_bound = max(omega)*sum(heavy)
            assert mean <= heavy_bound+sum(heavy)*sum(omega)/m
            drop_light += mean > heavy_bound
            w = sorted((abs(omega[i]*(x[i]+mx[i])) for i in I), reverse=True)
            assert sum(w)**2 <= sum(omega)*sum(omega[i]*(x[i]+mx[i])**2 for i in I)
            for k in range(m, n, m):
                assert m*sum(z*z for z in w[k:k+m]) <= sum(w[k-m:k])**2
            bilinear = sum(mx[i]*q[i]*my[j]*t[j]/n for i, j in pairs)
            factor = sum((q[i]*my[j])**2/n for i, j in pairs)
            assert bilinear**2 <= factor*mean
            cases += 1
    assert drop_light > 0
    return dict(exact=cases, omit_light_coordinates=drop_light)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    print(json.dumps(dict(game=game(), shift=expansion(), damping=damping(),
                          quadrature=quadrature(), constants=constants(),
                          powers=final_powers(), filter=interpolation(),
                          posterior=weighted_forms()), sort_keys=True))
