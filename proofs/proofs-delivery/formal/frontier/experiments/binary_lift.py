"""Exact 20-to-80 binary lift for one h=L=m=2 hidden-chain instance.

Run `python binary_lift.py` from any directory. All computations use only
Python's standard library and the accompanying product_chain.Board oracle.
"""
from fractions import Fraction as F

from product_chain import Board


D = 4


def binary_lift(base):
    """Use the same (u+v) mod D block convention as FrontCirculant.raw."""
    n = len(base)
    targets = [[int(D * q) for q in row] for row in base]
    assert all(targets[i][j] == D * base[i][j] and 0 <= targets[i][j] <= D
               for i in range(n) for j in range(n))
    return [[int((i % D + j % D) % D < targets[i // D][j // D])
             for j in range(n * D)] for i in range(n * D)]


def best_responses(board, x, y):
    assert len(board) == len(x) == len(y)
    assert sum(x) == sum(y) == 1 and min(x) >= 0 and min(y) >= 0
    high = max(sum(q * w for q, w in zip(row, y)) for row in board)
    low = min(sum(q * w for q, w in zip(col, x)) for col in zip(*board))
    return low, high


def project(x):
    return [sum(x[i:i+D]) for i in range(0, len(x), D)]


def split_mass(x, uniform):
    return [w / D if uniform else w * int(u == 0) for w in x for u in range(D)]


def check_projection_coefficients(base, binary):
    n = len(base)
    for i in range(n):
        for j in range(n):
            q = base[i][j]
            # For fixed original row i and ANY binary column strategy y,
            # the mean of the D row-clone payoffs is exactly (A project(y))[i].
            # Verifying for every pure binary column checks every coefficient.
            for v in range(D):
                assert sum(binary[D*i+u][D*j+v] for u in range(D)) == D * q
            # Dually average the payoff to x over the clones of each j.
            for u in range(D):
                assert sum(binary[D*i+u][D*j+v] for v in range(D)) == D * q
    # A maximum dominates its group mean and a minimum is bounded by that
    # mean. Subtracting therefore gives gap(base,project x,project y)
    # <= gap(binary,x,y) for every pair, with no uniformity assumption on x,y.


def certificates(b, strong):
    x, y = [F(0)] * b.n, [F(0)] * b.n
    marked = [role*b.M + slot for role, slot in enumerate(b.slots)]
    if strong:
        for i in marked:
            x[i] = F(1, 5)
        for p, terminal in enumerate(b.words):
            y[p * b.M + (terminal ^ 1)] = F(1, 10)
            y[p * b.M + terminal] = F(3 if p == 0 else 1, 10)
        y[b.h * b.M] = 1 - sum(y)
    else:
        x[marked[-1]] = F(1)
        for p, terminal in enumerate(b.words):
            y[p * b.M + terminal] = F(1, 2)
    return x, y


def main():
    b = Board(2, 2, 2, slots=(1, 3, 0, 2, 1), digits=(0, 1, 1, 0))
    for strong in (False, True):
        base = [[F(b.h + b.get(i, j, strong), 2*b.h) for j in range(b.n)] for i in range(b.n)]
        target = F(11, 20) if strong else F(1, 2)
        binary = binary_lift(base)
        assert len(base) == 20 and len(binary) == 80
        assert set(q for row in binary for q in row) == {0, 1}
        check_projection_coefficients(base, binary)
        x, y = certificates(b, strong)
        assert best_responses(base, x, y) == (target, target)
        assert best_responses(binary, split_mass(x, True), split_mass(y, True)) == (target, target)
        # Put the entire mass of each action on its first clone. An asymmetric
        # clone strategy need not be a binary equilibrium, even when it projects to one.
        xx, yy = split_mass(x, False), split_mass(y, False)
        assert project(xx) == x and project(yy) == y
        blo, bhi = best_responses(binary, xx, yy)
        plo, phi = best_responses(base, project(xx), project(yy))
        assert phi - plo < bhi - blo
        label = 'strong' if strong else 'weak'
        print(f'{label}: 20x20 -> 80x80, all 400 blocks binary, all 3200 clone row/column sum identities exact; '
              f'base and lifted saddle value {target}; concentrated-clone gap {bhi-blo} -> projected gap {phi-plo}.')


if __name__ == '__main__':
    main()

