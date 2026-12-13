"""Exact finite checks for the endpoint example and centered 2-by-2 experiment."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json


def endpoint_check():
    # At r=1/8 and common posterior a >= 1/2 this is the smallest
    # possible ratio (1+a^2 r^2)/(1-a^2 r^2) for one opposite pair.
    z = (F(1, 8) * F(1, 2)) ** 2
    ratio = (1 + z) / (1 - z)
    if not (ratio == F(257, 255) and ratio < 2 < ratio ** 128):
        raise ArithmeticError("endpoint comparison failed")
    return {"one_pair_ratio": str(ratio), "pairs": 128,
            "exceeds_sum": ratio ** 128 > 2}


def board_law(rows, columns):
    law = {}
    for signs in product((-1, 1), repeat=4):
        prob = F(0)
        for b, c, t, u in product(rows, rows, columns, columns):
            mass = rows[b] * rows[c] * columns[t] * columns[u]
            for sign, (bias, scale) in zip(signs, product((b, c), (t, u))):
                mass *= (1 + sign * bias * scale) / 2
            prob += mass
        law[signs] = prob
    if min(law.values()) < 0 or sum(law.values()) != 1:
        raise ArithmeticError("invalid board law")
    return law


def centered_check():
    weak = {-F(1, 2): F(1)}
    strong = {F(0): F(1, 2), -F(1): F(1, 2)}
    columns = {F(1): F(1, 3), -F(1, 2): F(2, 3)}
    p = board_law(weak, columns)
    q = board_law(strong, columns)

    @lru_cache(None)
    def tv(prefix, left):
        # Each feasible prefix fixes a cylinder. Its two masses are
        # unconditional, so the child contributions add without reweighting.
        best = abs(sum(p[w] - q[w] for w in p
                       if all(y in (0, x) for x, y in zip(w, prefix)))) / 2
        if left:
            for j, sign in enumerate(prefix):
                if sign == 0:
                    best = max(best, sum(tv(prefix[:j] + (x,) + prefix[j+1:],
                                            left - 1) for x in (-1, 1)))
        return best

    values = [tv((0, 0, 0, 0), k) for k in range(5)]
    if values != [0, 0, 0, 0, F(3, 128)]:
        raise ArithmeticError("unexpected adaptive total variation")
    return {"boards": len(p), "tv_by_cap": [str(v) for v in values]}


if __name__ == "__main__":
    print(json.dumps({"endpoint": endpoint_check(), "centered": centered_check()},
                     sort_keys=True))
