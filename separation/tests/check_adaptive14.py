"""Small exact tests for Appendix G.4 and the value argument in Appendix G.3.

Run with the Python standard library only. The finite example challenges the
conditioning and counting identities, not the asymptotic hypotheses.
"""
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod

MEANS = (F(1, 2), F(3, 4))
PRIOR = (F(3, 4), F(1, 4))
NU = F(1, 2)
ROUNDS = 5


def require(result, message):
    if not result:
        raise AssertionError(message)


def actions(history):
    """Yield (row, column, complement flag, probability) at this prefix."""
    turn = len(history)
    if turn < 2:
        x = F(1, 3) if turn == 0 or history[0][-1] == 1 else F(2, 3)
        y = F(2, 5) if turn == 0 or history[0][0] == 0 else F(3, 5)
        for i, j in product((0, 1), repeat=2):
            yield i, j, 0, (x if i else 1 - x) * (y if j else 1 - y)
    elif turn == 2:
        yield (*history[0][:2], 1, F(1))
    elif turn == 3:
        yield int(history[2][-1] == history[1][-1]), int(history[0][-1] == 1), 0, F(1)
    else:
        yield (*history[3][:2], int(history[0][0] == history[1][0]), F(1))


def likelihood(bit, complement, sign):
    return (1 - sign * NU * (bit ^ complement)) / 2


def posterior_test():
    # Joint mass of transcript and two typed rows. No factorization of the
    # posterior is assumed when enumerating the experiment.
    weights = defaultdict(Counter)

    def walk(bits, types, history, weight):
        if len(history) == ROUNDS:
            state = ((types[0], *bits[:2]), (types[1], *bits[2:]))
            weights[history][state] += weight
            return
        for i, j, complement, p in actions(history):
            for sign in (1, -1):
                step = (i, j, complement, sign)
                a = likelihood(bits[2 * i + j], complement, sign)
                walk(bits, types, history + (step,), weight * p * a)

    count = 0
    for types in product((0, 1), repeat=2):
        for bits in product((0, 1), repeat=4):
            weight = PRIOR[types[0]] * PRIOR[types[1]]
            weight *= prod(MEANS[types[k // 2]] if bits[k] else 1 - MEANS[types[k // 2]]
                           for k in range(4))
            walk(bits, types, (), weight)
            count += 1
    require(count == 64 and len(weights) == 512, "state or leaf count")
    total = error = informative = F(0)
    for history, joint in weights.items():
        p = sum(joint.values())
        total += p
        ratios = [F(1)] * 4
        for i, j, complement, sign in history:
            ratios[2 * i + j] *= (likelihood(1, complement, sign) /
                                  likelihood(0, complement, sign))
        informative += p * sum(t > 2 or t < F(1, 2) for t in ratios)
        rows = [Counter(), Counter()]
        for (u, v), mass in joint.items():
            rows[0][u] += mass
            rows[1][v] += mass
        require(len(joint) == count and min(joint.values()) > 0, "leaf support")
        for (u, v), mass in joint.items():
            require(p * mass == rows[0][u] * rows[1][v], "row factorization")
        for i, row in enumerate(rows):
            for k, z in enumerate(MEANS):
                w = sum(v for u, v in row.items() if u[0] == k)
                for j in range(2):
                    f = sum(v for u, v in row.items() if u[0] == k and u[1 + j]) / w
                    t = ratios[2 * i + j]
                    require(f == z * t / (1 - z + z * t), "posterior mean")
                    error += w * (f - z) ** 2
    require(total == 1, "law normalization")
    require(error <= ROUNDS * NU ** 2, "quadratic budget")
    require(informative <= 256 * error, "informative count")
    require(error == F(8133792108481073597, 118729354598959104000), "displacement regression")
    require(informative == F(12922277, 14745600), "count regression")
    return dict(hidden_states=count, transcripts=len(weights), mass=str(total),
                displacement=str(error), informative=str(informative))


def retention_test():
    count = 0
    for m in range(4, 19):
        for k in range(1, m // 4 + 1):
            for r in range(k // 2 + 1):
                by_count = F(comb(m - k - r, k - r), comb(m - k, k))
                by_product = prod(F(k - j, m - k - j) for j in range(r))
                require(by_count == by_product, "retention probability")
                require(by_count >= F(k, 2 * m) ** r, "retention lower bound")
                count += 1
    require(count == 60, "retention test count")
    return count


if __name__ == "__main__":
    print(json.dumps(dict(posterior=posterior_test(), retention_cases=retention_test()),
                     sort_keys=True))

