"""Exact exponent checks for the growing-parameter posterior estimates.

This verifies algebra after the stated probabilistic bounds, not the truth
of those bounds. Only the Python standard library is needed.
"""
from fractions import Fraction as Q
import json


def check(layer_power):
    assert layer_power in (1, 2)
    stacked = layer_power == 2
    threshold = 15 if stacked else 14
    contraction = Q(3, 2) if stacked else 2
    iteration = 60 if stacked else 40
    start = 10 if stacked else 8
    # U = U_*, p = U^-48. Ignore poly(log S) factors by testing strict gaps.
    K, inverse, field, link, anchor = 48, 6, 3, 6, 6
    c, a, b, margin, delta = map(Q, ['.21', '.025', '.001', '.15', '1'])
    mean = max(inverse + field, Q(inverse, 2) + field)
    assert mean == 9
    # trace(inv0 E0 inv0) <= 2 ||inv0|| tr E0, diagonal entries <= 2.
    pure = Q(inverse + anchor, 2)
    diagonal = max(pure, inverse + delta)
    assert diagonal == 7
    # K_t >= H0/2 + E0.
    stability = max(inverse + link - K // 2, inverse - c * K)
    assert stability < 0
    correction = max(link + diagonal, link + 2 * mean) - K // 2
    maximum = max(link + diagonal - K // 2, link + 2 * mean - K)
    assert correction < delta and maximum < -c * K
    # A bound paying both inverse factors would NOT suffice.
    assert link + 2 * inverse + delta - K // 2 > -c * K

    # Bandwidth 96j approximation with error p^j. For
    # 96j < l <= 96(j+1), j<M, the exponent loss is at most
    # 96(j+1)/4000 - j, a decreasing affine function of j.
    width, span = 96, 4000
    loss = Q(width, span)
    assert loss < 1 and loss < a
    assert Q(1, span) < b
    assert Q(width, 2000) > a  # negative control
    assert anchor - K * (Q(1, 2) - margin) < 0
    weighted_inverse = inverse + layer_power
    weighted_mean = weighted_inverse + link
    weighted_diff = weighted_inverse + inverse
    assert weighted_mean == weighted_diff == 12 + layer_power
    # Exponents a_j,b_j for the three terms U^a_j p^b_j, after
    # removing sqrt(n) p^M. Same order as in the manuscript.
    terms = [(link + weighted_diff, margin - a + Q(1, 2) - b),
             (link + 1, Q(1, 2) - b),
             (link + weighted_mean + mean, 1 - a - b)]
    assert terms == [(18 + layer_power, Q('.624')), (7, Q('.499')),
                     (27 + layer_power, Q('.974'))]
    weighted_l2 = max(j - K * v for j, v in terms)
    assert weighted_l2 < -K * margin
    weighted_inf = max(j - K * (v - (Q(1, 2) if i < 2 else 0))
                       for i, (j, v) in enumerate(terms))
    assert weighted_inf < threshold

    # L7, then residual recursion. The coefficient of sqrt(kappa/n)
    # costs no more than sqrt(U^inverse U^link U^(link+mean)).
    moment = inverse + link + mean
    assert Q(inverse + link + link + mean, 2) <= moment
    residual = moment + Q(layer_power, 2) - K // 2
    assert residual < -contraction
    initial = link + layer_power + Q(layer_power, 2)
    assert initial < start
    # Exponents at J-1 minus those of the desired p^M bound.
    assert K - contraction * iteration < 0  # slopes are negative for every M >= 1
    min_gap = None
    for M in range(1, 1025):
        J = iteration * M + 2
        active = max(start - contraction * (J - 1), -3 * K * M)
        terminal = max(moment + active, inverse + active,
                       weighted_mean - K * (M + Q(1, 2) - a))
        gap = -K * M - terminal
        assert gap > 0
        min_gap = gap if min_gap is None else min(min_gap, gap)
        assert moment + start - contraction * (3 * M + 1) + K * M > 0  # negative control

    bv = 2 * link + 1
    trial_error = max(anchor, bv) + inverse
    assert trial_error == 19
    # projection error, energy, diagonal correction, B form
    trial = max(2 * trial_error + inverse, 2 * inverse + threshold,
                inverse + link + trial_error, inverse + bv)
    assert trial < 50
    return dict(mean_U=mean, diagonal_U=diagonal, stability_U=stability,
                global_l2_gap_U=delta-correction, global_max_gap_U=-c*K-maximum,
                weight_loss_p=loss, weighted_l2_gap_U=-K*margin-weighted_l2,
                weighted_max_gap_U=threshold-weighted_inf,
                residual_gap_U=-contraction-residual, worst_terminal_gap_U=min_gap,
                trial_gap_U=50-trial, M_checked=1024,
                negative_controls_rejected=3)


if __name__ == '__main__':
    print(json.dumps({'O(U) layers': check(1), 'O(U^2) layers': check(2)},
                     default=str, sort_keys=True, indent=2))

