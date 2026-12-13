"""Exact finite checks for the saddle-point sampling argument.

Only the Python standard library is used. Enumerate all binary 3-by-2
matrices, three cap levels, two pairs of linear costs and every empirical
row law of sample size three. The column simplex is unrestricted because
alpha <= 1/2. Thus the column strategy is determined by a single number
q and a saddle point can be found by enumerating all cost crossings.

The script checks the deterministic estimates, ties, the integral
identity for the lower tail, and the fixed-vector estimate averaged over
the actual multinomial sample law. It does not test an asymptotic claim
or replace the probability proof.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


ROWS = range(3)
UNIFORM = (F(1, 3),) * 3
ZERO, ONE = F(0), F(1)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def tail_optimizer(cost, law, alpha):
    """Greedily fill the cheapest alpha mass, then normalize."""
    p = [ZERO] * 3
    remaining = alpha
    for i in sorted(ROWS, key=cost.__getitem__):
        selected = min(law[i], remaining)
        p[i] = selected / alpha
        remaining -= selected
    assert remaining == 0
    return p


def tail(cost, law, alpha):
    return dot(cost, tail_optimizer(cost, law, alpha))


def crossings(a, z):
    """All cost-order breakpoints for a+t*z on [0,1]."""
    points = {ZERO, ONE}
    for i in ROWS:
        for j in range(i):
            if z[i] != z[j]:
                t = (a[i] - a[j]) / (z[j] - z[i])
                if 0 < t < 1:
                    points.add(t)
    return sorted(points)


def line(a, z, t):
    return [a[i] + t * z[i] for i in ROWS]


def saddle_point(matrix, left, right, law, alpha):
    """Compute max_p min_q -p*left-right*q+eta*p*A*q exactly."""
    eta = alpha / (1 - alpha)
    a = [left[i] - eta * matrix[i][1] for i in ROWS]
    z = [eta * (matrix[i][1] - matrix[i][0]) for i in ROWS]
    slope = [right[1] - right[0] - z[i] for i in ROWS]

    def objective(q):
        return -tail(line(a, z, q), law, alpha) - right[1] + q * (right[1] - right[0])

    value, q = min((objective(t), t) for t in crossings(a, z))
    cost = line(a, z, q)
    # At a tie, opposite slope orders give the extreme subgradients.
    low = tail_optimizer([(cost[i], slope[i]) for i in ROWS], law, alpha)
    high = tail_optimizer([(cost[i], -slope[i]) for i in ROWS], law, alpha)
    lo, hi = dot(slope, low), dot(slope, high)
    if q == 0:
        weight = ONE
    elif q == 1 or lo == hi:
        weight = ZERO
    else:
        weight = -lo / (hi - lo)
    assert 0 <= weight <= 1
    p = [low[i] + weight * (high[i] - low[i]) for i in ROWS]
    # The row mixture is optimal at q, and q minimizes its linear payoff.
    assert dot(cost, p) == tail(cost, law, alpha)
    assert q * dot(slope, p) <= 0 <= (1 - q) * dot(slope, p)
    return value, q, p, cost


def transport(cost, p, empirical, alpha):
    """Transport a possibly tied optimizer, keeping its boundary split."""
    theta = [alpha * p[i] / UNIFORM[i] for i in ROWS]
    assert all(0 <= x <= 1 for x in theta)
    assert dot(theta, UNIFORM) == alpha
    before = [theta[i] * empirical[i] for i in ROWS]
    after = before.copy()
    mass = sum(before)
    if mass > alpha:
        for i in sorted(ROWS, key=cost.__getitem__, reverse=True):
            removed = min(after[i], mass - alpha)
            after[i] -= removed
            mass -= removed
    else:
        for i in sorted(ROWS, key=cost.__getitem__):
            added = min(empirical[i] - after[i], alpha - mass)
            after[i] += added
            mass += added
    assert sum(after) == alpha
    assert all(0 <= after[i] <= empirical[i] for i in ROWS)
    assert sum(abs(x - y) for x, y in zip(before, after)) == abs(sum(before) - alpha)
    updated = [x / alpha for x in after]
    assert dot(updated, cost) == tail(cost, empirical, alpha)
    return updated, sum(before) - alpha


def empirical_laws():
    """Compress all 3^3 ordered samples, retaining multinomial weights."""
    for i in range(4):
        for j in range(4 - i):
            counts = (i, j, 3 - i - j)
            multiplicity = factorial(3) // prod(factorial(c) for c in counts)
            yield tuple(F(c, 3) for c in counts), F(multiplicity, 27)


def check_integral(left, cost, empirical, alpha, expected_diff):
    z = [cost[i] - left[i] for i in ROWS]
    times = crossings(left, z)
    integral = ZERO
    for start, end in zip(times, times[1:]):
        mid = line(left, z, (start + end) / 2)
        p = tail_optimizer(mid, UNIFORM, alpha)
        updated, _ = transport(mid, p, empirical, alpha)
        integral += (end - start) * (dot(updated, z) - dot(p, z))
    assert integral == expected_diff
    return len(times) - 1


def check_game(matrix, alpha, left, right, counts):
    eta = alpha / (1 - alpha)
    value, q, p, cost = saddle_point(matrix, left, right, UNIFORM, alpha)
    base = tail(left, UNIFORM, alpha)
    gain = tail(cost, UNIFORM, alpha) - base
    mean_gain_error = ZERO
    mean_adjustment = ZERO
    mean_vector_errors = [ZERO, ZERO]
    for empirical, weight in empirical_laws():
        new_value, _, _, _ = saddle_point(matrix, left, right, empirical, alpha)
        updated, correction = transport(cost, p, empirical, alpha)
        mean_adjustment += weight * abs(correction)
        upper = -tail(cost, empirical, alpha) - right[1] + q * (right[1] - right[0])
        errors = [abs(dot(col, updated) - dot(col, p)) for col in zip(*matrix)]
        for j, error in enumerate(errors):
            mean_vector_errors[j] += weight * error
        # Q is uniform on two columns. Both pure columns are feasible.
        opponent_error = 2 * eta * max(errors)
        assert upper - opponent_error <= new_value <= upper
        new_base = tail(left, empirical, alpha)
        new_gain = tail(cost, empirical, alpha) - new_base
        mean_gain_error += weight * abs(new_gain - gain)
        counts["integral_segments"] += check_integral(
            left, cost, empirical, alpha, new_gain - gain
        )
        increment_error = abs((new_value + new_base) - (value + base))
        assert increment_error <= abs(new_gain - gain) + opponent_error
        counts["cases"] += 1
        counts["interior_column_optimum"] += 0 < q < 1
        counts["mass_adjustment_needed"] += correction != 0
        counts["strict_saddle_upper_bound"] += new_value < upper
        # Negative control: replacing the game by its value at q alone.
        counts["failures_without_opponent_error"] += increment_error > abs(new_gain - gain)
    assert mean_adjustment**2 <= alpha / 3
    assert 3 * alpha * mean_gain_error**2 <= 4 * eta**2
    for col, mean_error in zip(zip(*matrix), mean_vector_errors):
        assert 3 * alpha * mean_error**2 <= 4 * max(col)**2


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O to retain the exact checks.")
    assert sum(weight for _, weight in empirical_laws()) == 1
    counts = Counter()
    for matrix in product(product((ZERO, ONE), repeat=2), repeat=3):
        for alpha in (F(1, 2), F(2, 5), F(1, 3)):
            eta = alpha / (1 - alpha)
            left = [(1 + eta) * sum(row) / 2 for row in matrix]
            right = [(1 + eta) * sum(col) / 3 for col in zip(*matrix)]
            check_game(matrix, alpha, left, right, counts)
            check_game(matrix, alpha, [F(i, 6) for i in ROWS], [F(1, 7), ZERO], counts)
    assert counts["cases"] == 3840
    assert counts["failures_without_opponent_error"] == 649
    print("All exact checks passed.")
    for key, n in sorted(counts.items()):
        print(f"{key} = {n}")


if __name__ == "__main__":
    main()
