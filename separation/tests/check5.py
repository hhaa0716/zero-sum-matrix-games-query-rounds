"""Reproducible finite checks for the 5+eta proof. Python 3.9+, stdlib.

Run python -B check5.py in this folder. All arithmetic is integral or
rational. This is an algebra check, not a proof of a concentration
inequality, the posterior analysis, asymptotics or the query lower bound.
"""
from fractions import Fraction as Q
from itertools import permutations, product
import json


def require(ok, context):
    if not ok:
        raise AssertionError(context)


def path_checks():
    # Every length-five path on two coordinates, in both orientations.
    # For any adaptive path, the past weights must precede that update.
    choices = list(product(range(2), (-2, -1, 1, 2)))
    n_paths = omitted = 0
    for increments in product(choices, repeat=5):
        m = [0, 0]
        high = [0, 0]
        low = [0, 0]
        old_high = old_low = new_high = 0
        for i, step in increments:
            old_high += step * high[i]
            old_low -= step * low[i]
            m[i] += step
            high[i] = max(high[i], m[i])
            low[i] = max(low[i], -m[i])
            new_high += step * high[i]
        for sign, peak, previous in ((1, high, old_high), (-1, low, old_low)):
            left = sum(x*x for x in peak)
            dot = sign * sum(u*v for u, v in zip(peak, m))
            require(left <= 2*(dot-previous), ('summation by parts', increments))
        omitted += int(sum(x*x for x in high) >
                       2*(sum(u*v for u, v in zip(high, m))-new_high))
        n_paths += 1
    require(omitted > 0, "post-update weights must be distinguishable")
    return dict(paths=n_paths, signed_tests=2*n_paths, wrong_post_read=omitted)


def trimmed_product_checks():
    # Rows and columns have final degrees 3,2,2. For threshold 2 the
    # heavy vertices are row 0 and column 0, and u is column basis e_0.
    edges = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2))
    orders = linear_tests = omitted_diagonal = omitted_heavy = 0
    for order in permutations(edges):
        x = [[0]*3 for _ in range(3)]
        y = [[0]*3 for _ in range(3)]
        row = [0]*3
        col = [0]*3
        v = [0]*3
        d = 0
        for t, (j, i) in enumerate(order):
            keep = row[j] < 2 and col[i] < 2
            xi = ((-1)**(i+j+t))*(t+1)
            # Increment of the linear part of Y^T X u. In the actual
            # experiment xi is fresh. Here deterministic integers suffice.
            if i == 0:
                for l in range(3):
                    v[l] += xi*y[j][l]
            if keep:
                v[i] += xi*x[j][0]
                if i == 0:
                    d += xi*xi
            x[j][i] = xi
            if keep:
                y[j][i] = xi
            row[j] += 1
            col[i] += 1
            raw = [sum(y[k][l]*x[k][0] for k in range(3)) for l in range(3)]
            require(raw == [v[0]+d, v[1], v[2]], ('linear update', t, order))
            omitted_diagonal += int(v != raw)
            linear_tests += 1
        for i in (1, 2):
            true = sum(x[j][i]*x[j][0] for j in (1, 2))
            require(true == v[i]-y[0][i]*x[0][0], ('heavy subtraction', i, order))
            omitted_heavy += int(true != v[i])
        orders += 1
    require(omitted_heavy and omitted_diagonal, 'negative controls')
    return dict(orders=orders, prefix_tests=linear_tests, final_tests=2*orders,
                wrong_no_diagonal=omitted_diagonal, wrong_no_heavy=omitted_heavy)


def exponent_checks():
    # An entry (q0,q1) means q0 + q1*eta. All comparisons are affine,
    # so exact tests at 0 and 1/2 suffice. A zero gap at 0 by itself
    # is allowed only for 0<eta<=1/2, not for a theorem at eta=0.
    # Use m <= O(R), p = R^P, b = R^B, rho = R^D.
    rows = {}
    for h in (Q(0), Q(1, 2)):
        P = -5-h
        B = -2-h/2
        D = -3-h/2
        t = h/500
        def check(label, lhs, rhs, strict=True):
            gap = Q(rhs)-Q(lhs)
            require(gap >= 0 and (not strict or h == 0 or gap > 0),
                    (label, h, lhs, rhs))
            rows.setdefault(label, []).append(str(gap))
        require(P == B+D and D <= B, 'degree parameters')
        # Every whitening term, including a possible four-layer tilt.
        white = {
            'light noise': 1+B/2, 'second coefficient': 2+P/2,
            'pure heavy product': 2+D, 'third coefficient': 3+D,
            'degree sandwich': 4+P, 'signal': 2+(1+P)/2,
            'signal replacement': 5+P, 'center': Q(9,2)+P,
            'centered product': 3+(1+D+P)/2,
        }
        for name, q in white.items():
            check(name, q+4*t, -h/8)
        check('Delta maximum after conjugation', -h/2+2*t, -h/8)
        check('Delta sum after conjugation', 4+h/4+P+2*t, -h/8)
        check('anchor net', 1+D/2, 0)
        check('Delta maximum induction', 5+h/4+5*t+P, -h/2)
        check('Delta sum induction', 2+5*t, 2+h/4)
        check('residual operator term A', B/2, -1)
        check('residual operator term B', 1+P/2, -1)
        check('moment contraction', 2+(1+P)/2, -2*h/5)
        # Divide logarithms by M. For M>=2, 3/M<=3/2.
        check('inverse tail', 1-30, 2*P)
        check('iteration tail', Q(3,2)-32, 2*P)
        check('damping residual', Q(3,2)+3*P, 5*P/2)
        check('initial layer weight', 5+h, Q(10**6,500)-t)
    return dict(affine_comparisons=len(rows), endpoints=['0 (limit only)', '1/2'],
                endpoint_gaps=rows)


if __name__ == '__main__':
    print(json.dumps(dict(maximal=path_checks(), trim=trimmed_product_checks(),
                          exponents=exponent_checks()), indent=2, sort_keys=True))
