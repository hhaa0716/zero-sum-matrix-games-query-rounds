"""Exact finite test of the posterior factorization and row potential in Section 2."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import prod


def require(ok, details):
    if not ok:
        raise ArithmeticError(details)


def program(board):
    """One deterministic adaptive rule. The third address bit requests a complement."""
    history = []

    def ask(i, j, complement=0):
        answer = board[3 * i + j] ^ complement
        history.append((i, j, complement, answer))
        return answer

    x = ask(0, 0)
    require(ask(0, 0, 1) == 1 - x, "inconsistent complement")
    i = 1 + x
    y = ask(i, 1)
    if x == y:
        if ask(3 - i, 2, 1):
            ask(i, 1, 1)
    elif ask(0, 1):
        ask(0, 2, 1)
    return tuple(history)


def check():
    # Local parameters only. No large-dimension bound is inferred from this test.
    s, p, pi, d, u = F(1, 200), F(1, 2), F(1, 10), 2, F(1, 20)
    q = p + 8 * s
    b = 1 + 342 * s * s
    types = list(product((0, 1), repeat=3))
    laws = defaultdict(lambda: defaultdict(F))
    leaves = set()
    examples = 0
    for board in product((0, 1), repeat=9):
        path = program(board)
        leaves.add(path)
        for marks in types:
            weight = prod(pi if marked else 1 - pi for marked in marks)
            for i, marked in enumerate(marks):
                a = q if marked else p
                for bit in board[3 * i:3 * i + 3]:
                    weight *= a if bit else 1 - a
            for length in range(len(path) + 1):
                laws[path[:length]][marks] += weight
            examples += 1

    potentials, mass = {}, {}
    posteriors = 0
    for h, law in laws.items():
        mass[h] = sum(law.values())
        require(mass[h] > 0, ("null prefix", h))
        # Recover each underlying bit exactly once, including cached complements.
        raw = {(i, j): v ^ c for i, j, c, v in h}
        rho = []
        potentials[h] = []
        for i in range(3):
            values = [v for (row, _), v in raw.items() if row == i]
            ratio = prod(q / p if z else (1 - q) / (1 - p) for z in values)
            t = pi * ratio / (1 - pi + pi * ratio)
            rho.append(t)
            correction = u * b ** (d - len(values)) / t if len(values) <= d else 0
            potentials[h].append(2 * t + correction)
        for marks in types:
            predicted = prod(t if x else 1 - t for x, t in zip(marks, rho))
            require(law[marks] / mass[h] == predicted, ("posterior", h, marks))
            posteriors += 1

    drift = 0
    for h in laws:
        if h in leaves:
            continue
        children = [k for k in laws if k and k[:-1] == h]
        require(sum(mass[k] for k in children) == mass[h], ("child masses", h))
        for i in range(3):
            weighted = sum(mass[k] * potentials[k][i] for k in children)
            require(weighted <= mass[h] * potentials[h][i], ("drift", h, i))
            drift += 1
    total = sum(mass[h] for h in leaves)
    require(total == mass[()] == 1, ("total mass", total))
    counts = (examples, len(laws), len(leaves), posteriors, drift)
    require(counts == (4096, 23, 10, 184, 39), ("coverage", counts))
    return dict(weighted_instances=examples, prefixes=len(laws), leaves=len(leaves),
                posterior_equalities=posteriors, drift_inequalities=drift,
                terminal_mass=str(total))


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
