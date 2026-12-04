"""Exact four-action checks for the two-scale upper bound (Python standard library).

The fixed masks and draws test the deterministic steps on one possible path.
The last test uses small illustrative caps to exercise both truncation tails.
The theorem's conservative confidence parameters are not estimated on four actions.
"""
from fractions import Fraction as F
from itertools import product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def payoff(matrix, x, y):
    return dot(x, [dot(row, y) for row in matrix])


def row_mix_payoffs(matrix, x):
    return tuple(dot(x, col) for col in zip(*matrix))


def sup_distance(x, y):
    return max(abs(a - b) for a, b in zip(x, y))


def vertices(small, large):
    # The full local polytope has 0 <= v <= large, v <= u <= small,
    # where u = x1+x2+x3 and v = x2+x3. Split v at either endpoint.
    corners = ((0, 0), (small, 0), (small, large), (large, large))
    return sorted({(1-u, u-v, v-z, z) for u, v in corners for z in (0, v)})


def check_proxy():
    small, large = F(1, 4), F(1, 16)  # a=e=1/4 in the two-scale proof
    a = ((F(1, 2), F(1, 4), 0, F(1, 8)),
         (F(3, 4), F(1, 2), 1, 1),
         (1, 1, 1, 1),
         (F(127, 128), 1, 1, 1))
    cells = tuple(product(range(4), repeat=2))
    # Small pools {0}, large pools {1}. Read complete small lines and
    # the crossing of the two unions. Only paid cells enter the proxy.
    first = {(i, j) for i, j in cells if i == 0 or j == 0 or (i < 2 and j < 2)}
    observed = {(i, j): a[i][j] for i, j in first}
    proxy = tuple(tuple(observed.get((i, j), 0) for j in range(4)) for i in range(4))
    policies = vertices(small, large)
    saddles = []
    discrepancies = []
    for x, y in product(policies, repeat=2):
        w = payoff(proxy, x, y)
        if all(payoff(proxy, x1, y) <= w for x1 in policies) and all(
                w <= payoff(proxy, x, y1) for y1 in policies):
            saddles.append((x, y, w))
        missing_mass = sum(x[i] * y[j] for i, j in cells if (i, j) not in first)
        err = payoff(a, x, y) - w
        assert 0 <= err <= missing_mass <= 2 * small * large
        discrepancies.append(err)
    # Bilinearity extends these vertex tests to both full local polytopes.
    assert len(saddles) == 1
    x, y, w = saddles[0]
    assert x == y == (F(3, 4), F(3, 16), F(1, 16), 0)
    assert max(discrepancies) == 2 * small * large - large**2 == F(7, 256)
    print("First batch: %d/16 cells; %d local vertices, %d vertex pairs."
          % (len(first), len(policies), len(discrepancies)))
    print("Certified local saddle x=y=(%s), proxy value=%s." % (", ".join(map(str, x)), w))
    print("Max true-proxy discrepancy=%s; product bound=%s."
          % (max(discrepancies), 2 * small * large))

    # One fixed realization of 16 draws on each side, exactly matching each
    # local policy. Their full-line observations determine both payoff vectors.
    draws = [0]*12 + [1]*3 + [2]
    emp = tuple(F(draws.count(i), len(draws)) for i in range(4))
    assert emp == x == y
    second = {(i, j) for i, j in cells if i in draws or j in draws} - first
    observed.update({(i, j): a[i][j] for i, j in second})
    row_guarantees = [sum(emp[i] * observed[i, j] for i in set(draws)) for j in range(4)]
    col_guarantees = [sum(emp[j] * observed[i, j] for j in set(draws)) for i in range(4)]
    v, e = F(3, 8), F(1, 4)
    assert min(row_guarantees) == F(1, 4) > v-e
    assert max(col_guarantees) == 1 >= v+e
    assert set(cells) - set(observed) == {(3, 3)}
    print("Second batch: %d new cells; row lower certificate %s > v-e=%s; "
          "cell (3,3) still unread." % (len(second), min(row_guarantees), v-e))
    return a


def check_truncation(a):
    # Keep the same true payoff matrix. In this test the small pool is {3}
    # and the large pool is {1,3}. Compare the clipping witness to the original
    # vector on ALL four true columns. Caps 1 and 2 are intentionally small:
    # the theorem's dimension-dependent caps would make all tails zero at n=4.
    ref = (F(1, 8), F(1, 8), F(1, 8), F(5, 8))  # (pure action 3 + uniform)/2
    q = (F(0), F(0), F(35, 128), F(93, 128))
    us = tuple(map(min, q, ref))
    ul = tuple(min(t, 2*r) for t, r in zip(q, ref))
    block = tuple(b-c for b, c in zip(ul, us))
    tail = tuple(t-b for t, b in zip(q, ul))
    # Outside the small/large pools, row 2 can transfer mass to row 3:
    # their true payoff vectors differ by exactly 1/128 on the first column.
    rep0 = (0, 0, 0, sum(us))
    rep1 = (0, 0, 0, sum(block))
    rep = tuple(l+m+r for l, m, r in zip(rep0, rep1, tail))
    d0 = sup_distance(row_mix_payoffs(a, us), row_mix_payoffs(a, rep0))
    d1 = sup_distance(row_mix_payoffs(a, block), row_mix_payoffs(a, rep1))
    total = sup_distance(row_mix_payoffs(a, q), row_mix_payoffs(a, rep))
    hs, hl = 1 - sum(us), sum(tail)
    delta = F(1, 64)  # e/16 for e=1/4
    assert 0 < hl == F(3, 128) <= F(1, 16)
    assert 0 < hs == F(1, 4)
    assert sum(rep) == 1 and min(rep) >= 0
    assert sum(rep[:3]) <= hs and rep[0] + rep[2] <= hl
    assert 0 < d0 <= delta and 0 < d1 <= delta and total <= d0+d1 <= 2*delta
    print("Clipping with caps 1,2: small/large tails=%s,%s; outside pools=%s,%s."
          % (hs, hl, sum(rep[:3]), rep[0]+rep[2]))
    print("Both block errors=%s,%s; composed error=%s <= 2*delta=%s." % (d0,d1,total,2*delta))


if __name__ == "__main__":
    check_truncation(check_proxy())
