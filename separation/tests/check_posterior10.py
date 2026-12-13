"""Rational-exponent and finite checks for H.4's posterior argument.

These checks are conditional on the matrix estimates and on the stated
probability bounds.  No inference of a general theorem from sampling is made.
"""
from fractions import Fraction as F
from math import comb
import json


def budgets():
    # Exponents are in units of log R.  All bounds have spare room to absorb
    # fixed powers of log S.  We allow up to 12 weight steps in one update.
    b = F(20, 3)
    tau = F(7, 3)
    a = b - tau
    slope = F(1, 1000)
    slack = 12 * slope
    sup = -F(1, 4)
    l1 = 2 + F(1, 8) - b    # normalized by n
    contraction = F(1, 4)
    assert a == F(13, 3)
    assert max(2-a, 2-b) < 0
    # Q diag(D) Q0^T for D=Delta.  The incidence sum uses l1/n per layer.
    assert max(sup, 2+l1) < -F(1, 8)
    # Geometric series in layer distance.  Q-tilted inverse with block
    # radius 4 and norm of its perturbation at most R^(-1/8).
    assert 4 * slope < F(1, 8)
    # Weighted dg(K^-1 (E+Delta) H0^-1).  E has weighted max O(1)
    # and weighted l1/n O(p), removing the common factor p^M.
    dg_sup = max(0, sup, 2-b, 2+l1)
    dg_l1 = 2 + max(-b, l1)
    # Pure-noise dg error p^(2M) for large M and B's rank-free
    # Frobenius contribution O(poly(R)/sqrt(n)) can be absorbed.
    # Weighted m^2 costs R^2 p in l1/n, but only p against lambda.
    mean_l1 = 2 - b
    mean_degree = -b
    next_sup = slack + 2 + max(dg_l1, mean_l1)
    next_l1 = slack + 2 + max(dg_sup - b, mean_degree)
    assert next_sup < sup and next_l1 < l1
    # The asymptotic lower bound exponent for p is b*(3/2).
    assert b * F(3, 2) == 10
    # w_i = sqrt(lambda_i)*(1+R sqrt(lambda_i)).
    # If lambda_i=R^-v, 0<=v<=b, put g(v)=max(0,1-v/2).
    # The product P_i m is bounded using the sparse restriction on m.
    # The resulting log R exponent of sqrt(n) ||Q P_i m|| is
    # 2-b/2+v/2+g(v), a convex function with maximum at an endpoint.
    for v in [F(0), F(2), b]:
        gain = max(0, 1 - v / 2)
        assert 2 - b / 2 + v / 2 + gain <= 2
    # Norm coefficient in (L7) is R^2/sqrt(n). The preceding
    # residual has cost R sqrt(np) per layer by the degree estimate.
    drift = 2 + 1 - b/2
    assert drift < -contraction
    # Initial L_{-1} <= R^3 after absorbing logarithms. An additive
    # error p^(5M/2) accumulates at most twice, absorbed by R.
    for M in range(1, 1025):
        J = 120*M+2
        assert 3 - 3*b*M < -F(5,2)*b*M
        final = max(3 - contraction * J, 1 - F(5,2)*b*M)
        assert final < -2*b*M
        # A fixed polynomial R^4 loss in the linear transfer suffices.
        assert 4 + final < -b*M
    assert 120 * contraction > 2*b
    # Bad event discarded only after the divergence identity:
    # k=O(S^2), ||X||_{2*kappa} <= exp(O(k log n)).
    # kappa=O(log^20 n), failure exp(-log^50 n).
    assert 50 - 20 > 2
    # Controls whose modified estimates are not strong enough.
    bad = {
        'two_inverse_norms_on_diagonal': 2 + (4 + l1) >= sup,
        'global_mean_square_in_degree_sum': 2 + mean_l1 >= l1,
        'no_whitening_in_L7': 2 + 2 - b/2 >= 0,
        'no_degree_correction_in_w': 2 + 1 + 1 - b/2 >= 0,
        'borderline_budget_R_minus_6': 2 + 1 - 6//2 >= 0,
        'insufficient_iterations': 20 * contraction < b,
        'weak_bad_event_before_holder': 15 - 20 <= 1,
    }
    assert all(bad.values())
    return {'delta_infty_margin':sup-next_sup, 'delta_l1_margin':l1-next_l1,
            'moment_margin':-contraction-drift, 'negative_controls':len(bad)}


def normal_moment(k):
    if k % 2:
        return 0
    z = 1
    for i in range(1, k, 2):
        z *= i
    return z


def full_integral():
    # For a scalar standard normal U, Y=U^2-1.  The integration
    # identity holds on the whole line. On |U|<=1/(4k), its signed
    # remainder is strictly positive pointwise when k is even.
    for k in range(2, 66, 2):
        left = sum(comb(k, j)*(-1)**(k-j)*normal_moment(2*j)
                   for j in range(k+1))
        right = 2*(k-1)*sum(
            comb(k-2, j)*(-1)**(k-2-j)*normal_moment(2*j+2)
            for j in range(k-1))
        assert left == right
        radius = F(1, 4*k)
        assert (1-radius**2)**2 > 2*(k-1)*radius**2
    return {'full_scalar_identities':32, 'reject_indicator_inside_integral':32}


if __name__ == '__main__':
    print(json.dumps({'exponents':budgets(),'posterior':full_integral()},
                     sort_keys=True, default=str))

