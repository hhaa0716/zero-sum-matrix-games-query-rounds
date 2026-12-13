"""Exact finite checks for the support-pair search. Python 3.11+, stdlib.

Enumerate LP vertices over the rationals, including degenerate optimizers.
Compare the hidden global optimum faces with a search using subgame labels.
Use a fixed random stream for reproducible pivot choices and larger games.
These checks cover finite examples only.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("small-support saddle search check failed")


def solve(rows):
    """Unique solution of an augmented square system, or None if singular."""
    a = [list(map(Q, row)) for row in rows]
    for k in range(len(a)):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return None
        a[k], a[pivot] = a[pivot], a[k]
        scale = a[k][k]
        a[k] = [b/scale for b in a[k]]
        for i, row in enumerate(a):
            if i != k and row[k]:
                a[i] = [c-row[k]*b for c, b in zip(row, a[k])]
    return tuple(row[-1] for row in a)


def negate_transpose(a):
    return tuple(tuple(-v for v in row) for row in zip(*a))


def restrict(a, rows, cols):
    return tuple(tuple(a[i][j] for j in cols) for i in rows)


def subsets(n):
    return [s for h in range(1, n+1) for s in combinations(range(n), h)]


@lru_cache(None)
def optimum(a):
    """Row maximin value, support union and all row optimum vertices.

    With s positive coordinates a vertex needs s independent tight
    payoff constraints in addition to the simplex equality and zeros.
    """
    m, n = len(a), len(a[0])
    best, vertices = None, set()
    for size in range(1, min(m, n)+1):
        for support in combinations(range(m), size):
            eq = [[1]*size+[0, 1]]
            for tight in combinations(range(n), size):
                sol = solve(eq+[[a[i][j] for i in support]+[-1, 0] for j in tight])
                if sol is None or min(sol[:-1]) <= 0:
                    continue
                u = sol[-1]
                if best is not None and u < best:
                    continue
                x = [Q(0)]*m
                for i, p in zip(support, sol[:-1]):
                    x[i] = p
                if any(sum(x[i]*a[i][j] for i in support) < u for j in range(n)):
                    continue
                if best is None or u > best:
                    vertices.clear()
                    best = u
                vertices.add(tuple(x))
    require(bool(vertices))
    union = tuple(i for i in range(m) if any(x[i] for x in vertices))
    return best, union, frozenset(vertices)


def label(a, I, J):
    local = restrict(a, I, J)
    u, rows, _ = optimum(local)
    w, cols, _ = optimum(negate_transpose(local))
    require(u == -w)
    return (u, int(rows == tuple(range(len(I))))-int(cols == tuple(range(len(J)))),
            len(I)-len(J), I, J)


def search(B, rows, cols, rng, check_drift=False):
    """Read one full row and column per update, with optional exact drift test."""
    U, L = {}, {}
    P = list(product(rows, cols))
    drift_checks = 0
    while P:
        if check_drift:
            # Sum the number of survivors over every possible next pivot.
            total = sum(B[i, J] > B[I, j] and
                        (i not in U or U[i] > B[I, j]) and
                        (j not in L or B[i, J] > L[j])
                        for I, J in P for i, j in P)
            require(2*total <= len(P)**2)
            drift_checks += 1
        I, J = rng.choice(sorted(P))
        for i in rows:
            U[i] = min(U.get(i, B[i, J]), B[i, J])
        for j in cols:
            L[j] = max(L.get(j, B[I, j]), B[I, j])
        P = [(i, j) for i, j in P if U[i] > L[j]]
        require((I, J) not in P)
    upper = max(U.values())
    lower = min(L.values())
    require(max(min(B[i, j] for j in cols) for i in rows) <= upper)
    require(upper <= lower <= min(max(B[i, j] for i in rows) for j in cols))
    return upper, lower, drift_checks


def row_certificate(a, I, J, u):
    """Check a row-side witness using only rows I of the original game."""
    strip = restrict(a, I, range(len(a[0])))
    v, union, vertices = optimum(strip)
    if u != v or len(union) != len(I):
        return None
    x = [sum(t[i] for t in vertices)/len(vertices) for i in range(len(I))]
    for j, col in enumerate(zip(*strip)):
        payoff = sum(p*c for p, c in zip(x, col))
        if (payoff != u if j in J else payoff <= u):
            return None
    return frozenset(tuple(t[I.index(i)] if i in I else Q(0) for i in range(len(a)))
                     for t in vertices)


def check_game(a, rng, trials, counts):
    m, n = len(a), len(a[0])
    dual = negate_transpose(a)
    v, X, xverts = optimum(a)
    w, Y, yverts = optimum(dual)
    require(v == -w)
    rows, cols = subsets(m), subsets(n)
    B = {(I, J): label(a, I, J) for I, J in product(rows, cols)}
    counts["subgame_labels"] += len(B)
    target = B[X, Y]
    require(target[:2] == (v, 0))
    require(all(B[I, Y] < target for I in rows if I != X))
    require(all(B[X, J] > target for J in cols if J != Y))
    hi, lo, checks = search(B, rows, cols, rng, check_drift=(m == n == 2))
    counts["conditional_halving_checks"] += checks
    require(hi == lo == target)

    # Use the minimum vertex-support sizes, possibly smaller than the unions.
    k = min(sum(p > 0 for p in x) for x in xverts)
    ell = min(sum(p > 0 for p in y) for y in yverts)
    if k < len(X) or ell < len(Y):
        counts["smaller_optimal_support"] += 1
    values = {ij: d[0] for ij, d in B.items()}
    hi, lo, _ = search(values, [I for I in rows if len(I) == k],
                       [J for J in cols if len(J) == ell], trials)
    require(hi == lo == v)

    h, K = 1, max(len(X), len(Y))
    while True:
        hi, lo, _ = search(B, [I for I in rows if len(I) <= h],
                           [J for J in cols if len(J) <= h], trials)
        u, _, _, I, J = hi
        xv = row_certificate(a, I, J, u)
        yv = row_certificate(dual, J, I, -u)
        if xv is not None and yv is not None:
            require(h >= K and hi == lo == target)
            require(xv == xverts and yv == yverts)
            counts["verified_full_faces"] += 1
            break
        require(h < K)
        counts["rejected_small_bounds"] += 1
        h = min(2*h, max(m, n))


def check():
    rng, trials = Random(430), Random(431)
    counts = dict(subgame_labels=0, conditional_halving_checks=0,
                  smaller_optimal_support=0, verified_full_faces=0,
                  rejected_small_bounds=0)
    for m, n, alphabet, limit in [(2, 2, 5, None), (2, 3, 3, None), (3, 3, 2, None),
                                  (3, 3, 5, 100), (4, 4, 3, 12)]:
        if limit is None:
            games = product(range(alphabet), repeat=m*n)
        else:
            games = (tuple(rng.randrange(alphabet) for _ in range(m*n))
                     for _ in range(limit))
        count = 0
        for flat in games:
            a = tuple(tuple(flat[i*n:i*n+n]) for i in range(m))
            check_game(a, rng, trials, counts)
            count += 1
        counts[f"games_{m}x{n}_alphabet_{alphabet}"] = count
    require(counts["verified_full_faces"] == 1978)
    require(counts["subgame_labels"] == 53622)
    return counts


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
