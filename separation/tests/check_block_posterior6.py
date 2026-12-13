"""Finite independent checks for the coherent-chain posterior.

Only the Python standard library is required.  The concentration and
asymptotic statements are not inferred from these finite checks.
"""
from fractions import Fraction as F
from itertools import product
import json


from math import ceil


def powers(eta):
    # Exponents in R. Remove p^M from weighted bounds and n from masses.
    # eta=0 checks closed affine inequalities at the limiting endpoint.
    assert 0 <= eta <= F(1,2)
    beta, theta = 6+eta, eta/500
    cap, mass = -eta/2, 2+eta/4-beta
    b, rho = -(4+eta)/2, -(8+eta)/2
    assert b + rho == -beta and 1 + rho == -beta/2
    # Signal terms with one C factor: LL, replacement error, LH center,
    # centered Frobenius covariance trace. Each is at most R^3 sqrt(p).
    for frac in (b, rho):
        assert 3 + (1-beta+frac)/2 <= 3-beta/2
    assert 4+1-beta <= 3-beta/2
    assert 1+1+rho/2 == -eta/4
    assert 6+1+rho-beta <= 6-beta
    # Whitening error with no perturbation, then dense perturbation.
    for z in [1+b/2, 2+rho/2, 3+rho, 4-beta,
              3-beta/2, 4+(1-beta+rho)/2]:
        assert z <= -eta/4
        assert z + 4*theta <= -eta/8 - F(117,1000)*eta
    for z in [cap, 2+mass]:
        assert z + 2*theta <= -eta/8 - F(371,1000)*eta
    # T=blockdiag(norm(Lambda_i v_i)), V=E0+blockdiag(Delta_i).
    # The two whitened squared Frobenius norms use single block columns
    # for the diagonal part J0, and ||U||_F^2 on the off-diagonal part.
    xinf = 4*theta
    x1 = 1 + 2 + eta/4 + 4*theta - beta
    for z in [0,cap,2+mass,2-beta]:
        assert 4*theta + z <= xinf
        assert 1+2+2*theta-beta + 2*theta+z <= x1
    for z in [mass,-beta]:
        assert 1+2*theta + z <= x1
    for z in [x1,2+2*theta-beta]:
        assert 2+theta+z <= cap-1-F(6,25)*eta
    for z in [xinf-beta,2*theta-beta]:
        assert 2+theta+z <= mass-F(6,25)*eta
    next_sup = 2+theta+x1
    next_mass = 2+theta+xinf-beta
    assert next_sup == -1-F(37,50)*eta
    assert cap-next_sup == 1+F(6,25)*eta
    assert mass-next_mass == F(6,25)*eta

    # Lambda_i=R^-v, 0<=v<=beta.  Conditional center squared, normalized
    # by np, is R^2 m.  The heavy rank fraction is m rho.
    center2 = F(3)
    mu_center = 1 + (center2-beta)/2
    mu_rank = 1 + (1+rho)/2
    assert mu_center <= mu_rank == -F(1,2)-eta/4
    # On each resulting interval the min/max choices are fixed.  Endpoints
    # are affine in eta and ordered throughout [0,1/2].
    knots = [F(0),-2*mu_rank,1-mu_rank,F(2),F(3),beta]
    assert knots == sorted(knots)
    for v in knots:
        mu = max(-v/2,min(1-v,mu_rank))
        assert mu >= -v/2
        sparse = max(0,1-v/2)
        # Support estimate for the posterior mean.
        assert sparse-beta/2 <= -v/2
        # QPu and QP m_t, relative to R^2/sqrt(n).
        if v >= 1-mu_rank:
            assert sparse-v/2-mu <= 0
        if v <= 1-mu_rank:
            assert 2-beta/2-mu <= 0              # m_t
            assert 2+(1-beta)/2-v/2-mu <= 0      # noise to record
            assert mu_rank-mu <= 0               # centered conditional
            assert mu_center-mu <= 0             # conditional mean
        # Q r_t: split at R^-3.  The stronger first estimate contains
        # an additional factor R^(-1/4-eta/8) before rounding up.
        if v <= 3:
            assert mu+v/2 <= F(1,4)-eta/8
            assert 1+(3-beta)/2 <= 0            # Q on high degrees
            assert 2*mu+v+1 <= 2                # m times weighted sum
        if v >= 3:
            assert mu == -v/2
            assert 2*mu+center2 <= 0            # conditional means
    # Iteration, bandwidth and truncation for all M>=1.
    moment = 3-beta/2
    step = F(2,5)*eta
    assert -step-moment == eta/10
    assert 30 > 2*beta+2 and 32 > 2*beta+3
    assert beta/2 >= 3 and (eta == 0 or beta/2 > 3)
    assert 2000-theta > beta
    return True


def exponents():
    powers(F(0))
    powers(F(1,2))
    grid = [F(1,2), F(1,3), F(1,10), F(1,1000), F(1,10**9)]
    for eta in grid:
        powers(eta)
        beta, theta = 6+eta, eta/500
        step = F(2,5)*eta
        for M in range(1,1025):
            steps = ceil(80*M/eta)+2
            Mp = ceil(M/eta)
            assert 3-3*beta*M < -F(5,2)*beta*M
            terminal = max(3-step*steps,1-F(5,2)*beta*M)
            assert terminal < -2*beta*M
            assert 2-240*Mp*eta/8 < -2*beta*M
            assert theta*(10**6*Mp-1) >= beta*M
            assert 240*Mp*4 + 2 <= 1000*Mp < 10**6*Mp

    # Negative controls test the proposed comparisons, not impossibility.
    eta = F(1,10)
    beta, theta = 6+eta, eta/500
    b = -(4+eta)/2
    rho = -beta-b
    mu_rank = 1+(1+rho)/2
    mu_center = 2+(1-beta)/2
    bad = {
        "former_b": 1-beta+F(11,4) > -beta/2,
        "former_iterations": F(2,5)*eta*160 < 2*beta,
        "no_rescaled_truncation": 240*eta/8 < 2*beta,
        "lost_whitening_frobenius": -1-F(37,50)*eta+2 > -eta/2,
        "lost_degree_bound_for_mean": 2+5*theta+2 > 2+eta/4,
        "unconditioned_signal_bound": 3+(1-beta)/2 > 0,
        "conditional_centers_at_degree_minus_two": -2+3 > 0,
        "missing_rank_term_in_mu": mu_rank>mu_center,
        "no_cap_in_mu_at_degree_one": 2*1+1 > 2,
        "uncentered_light_vectors": 3+(1-beta)/2 > 0,
        "minimum_in_mu_without_conditional_QPu": 1 > max(0,mu_rank),
        "eta_zero_has_no_power_for_logs": 3-F(6,2) >= 0,
        "weak_failure_before_holder": 15-20 <= 1,
    }
    assert all(bad.values())
    return dict(interval="0 < eta <= 1/2 (affine endpoint certificate)",
                infty_margin="1+6 eta/25", mass_margin="6 eta/25",
                contraction_margin="eta/10", checked_ceilings=1024*len(grid),
                negative_controls=len(bad))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def matvec(T,x):
    return tuple(dot(row,x) for row in T)


def bil(x,T,y):
    return dot(x,matvec(T,y))


def block_checks():
    # One channel.  The test uses the identity, a shift, and a nontrivial
    # linear combination.  Matrices are scaled by a common denominator.
    vectors = list(product((-1,0,1),repeat=2))
    Tlist = [((1,0),(0,1)), ((0,1),(0,0)), ((1,-1),(0,1))]
    cases = scalar_fails = diag_fails = 0
    for T in Tlist:
        TT = list(zip(*T))
        for x,y,a,b in product(vectors,repeat=4):
            # x,y are latent vertices. a,b are trial directions.
            z = bil(x,T,y)
            y1 = bil(a,T,y)
            x1 = bil(x,T,b)
            w = bil(a,T,b)
            # | Re (s(i*t)^2 - s(0)^2) |, as a signed polynomial.
            # For s(z)=(x+za)^T T(y+zb), [z^2]s(z)^2 is the
            # diagonal curvature plus the two distinct mixed terms.
            def poly(t):
                return bil(tuple(u+t*v for u,v in zip(x,a)), T,
                           tuple(u+t*v for u,v in zip(y,b)))**2
            even_2 = (poly(1)+poly(-1))//2 - poly(0) - w*w
            diag = x1*x1+y1*y1
            expected = diag + 2*z*w + 2*y1*x1
            assert even_2 == expected
            scalar_fails += even_2 != diag+4*z*w
            # The quartic gradient uses the whole block, not only its
            # diagonal components. Test the left and right contractions.
            xp = matvec(T,y)
            yp = matvec(TT,x)
            assert dot(a,xp)*dot(x,xp) == y1*z
            assert dot(b,yp)*dot(y,yp) == x1*z
            diag_fails += sum(i*j*k*k for i,j,k in zip(a,x,xp)) != y1*z
            cases += 1
    assert scalar_fails > 0 and diag_fails > 0
    return dict(configurations=cases, scalar_mixed_rule_rejected=scalar_fails,
                dropped_internal_cross_terms_rejected=diag_fails)


def conditional_checks():
    # Fixed two-dimensional tests from opposite directions T y.
    # Gamma=I+E0+beta_target^2 PW+D^u; field h+beta_target g+Au.
    # Check completed-square differences against the raw likelihood.
    vectors = list(product((-1,0,1),repeat=2))
    directions = [(1,0),(0,1),(1,1),(1,-1)]
    cases = omitted = cross = 0
    for y,z in product(directions,repeat=2):
        D = tuple(tuple(y[i]*y[j]+2*z[i]*z[j] for j in range(2))
                  for i in range(2))
        for beta in (-1,0,1):
            Gamma = ((1+4+D[0][0], D[0][1]),
                     (D[1][0], 1+beta**2+D[1][1]))
            rhs = (2+y[0]-4*z[0], beta+y[1]-4*z[1])
            g,h = Gamma[0]
            i,j = Gamma[1]
            det = g*j-h*i
            assert det > 0
            adj = ((j,-h),(-i,g))
            a = tuple(F(t,det) for t in matvec(adj,rhs))
            assert matvec(Gamma,a) == rhs
            for x in vectors:
                raw = (dot(x,x) + 4*x[0]**2-4*x[0]
                       + beta**2*x[1]**2-2*beta*x[1]
                       + dot(x,y)**2-2*dot(x,y)
                       + 2*dot(x,z)**2+8*dot(x,z))
                shifted = tuple(u-v for u,v in zip(x,a))
                assert raw == bil(shifted,Gamma,shifted) - bil(a,Gamma,a)
                Dx = matvec(D,x)
                assert Dx == tuple(dot(y,x)*u+2*dot(z,x)*v for u,v in zip(y,z))
                invDx = tuple(F(t,det) for t in matvec(adj,Dx))
                resid = matvec(adj,(5*x[0],(1+beta**2)*x[1]))
                assert invDx == tuple(u-F(t,det) for u,t in zip(x,resid))
                # Noncommutativity makes replacing an operator-norm
                # argument by a symmetric-matrix comparison unsafe.
                cross += matvec(D,matvec(Gamma,x)) != matvec(Gamma,Dx)
                omitted += raw != bil(x,Gamma,x)-2*dot(rhs,x)-dot(Dx,x)
                cases += 1
    assert omitted and cross
    # Explicit counterexample to ||Gamma^-1 D||<=1 with noncommuting
    # positive semidefinite matrices: D=10*11^T, I+E0=diag(101,1).
    D = ((10,10),(10,10))
    adj = ((11,-10),(-10,111))
    det = 111*11-100
    x = (1,1)
    v = tuple(F(t,det) for t in matvec(adj,matvec(D,x)))
    assert dot(v,v) > dot(x,x)
    # Numerical constants in the compact examples are only convenient
    # finite checks. The proof uses ||Gamma^-1 D||=O(1).
    return dict(completed_square_tests=cases, omitted_D_rejected=omitted,
                commutation_rejected=cross,
                noncontraction_example_Gamma_inverse_D=True)


def projected_test():
    # Test z^T T(uu^T-H-mm^T) T^T z against the quadratic test
    # using T^T z.  A diagonal-only replacement can have another sign.
    vectors = list(product((-1,0,1),repeat=2))
    configs = wrong = 0
    for x,y,z in product(vectors,repeat=3):
        for off in (-1,0,1):
            T=((1,-1),(0,1))
            H=((2,off),(off,2))
            M=tuple(tuple(x[i]*x[j]-y[i]*y[j]-H[i][j] for j in range(2))
                    for i in range(2))
            TMT = tuple(tuple(bil(r,M,s) for s in T) for r in T)
            t=matvec(tuple(zip(*T)),z)
            target = dot(t,x)**2-dot(t,y)**2-bil(t,H,t)
            assert bil(z,TMT,z) == target
            wrong += sum(t[i]**2*M[i][i] for i in range(2)) != target
            configs += 1
    assert wrong > 0
    return dict(projected_quadratic_tests=configs, dropped_block_entries_rejected=wrong)


if __name__ == "__main__":
    print(json.dumps({"budget":exponents(), "blocks":block_checks(),
                      "conditional":conditional_checks(), "projection":projected_test()},default=str,sort_keys=True))
