"""Rational checks for posterior whitening, plus affine exponent accounting.
These tests do not prove concentration or asymptotic estimates."""
from fractions import Fraction as F
from random import Random
import json


def transpose(a):
    return list(zip(*a))


def product(a, *factors):
    for b in factors:
        assert len(a[0]) == len(b)
        columns = transpose(b)
        a = [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]
    return a


def diagonal(v):
    return [[x if i == j else 0 for j in range(len(v))] for i, x in enumerate(v)]


def frob2(a):
    return sum(x*x for row in a for x in row)


def norm_upper(a):
    # Symmetric input. Bound the operator norm by the maximum absolute row sum.
    return max(sum(abs(x) for x in row) for row in a)


def audit():
    rng = Random(4488091)
    layers = [2, 8, 1, 4, 16]
    blocks = [range(2), range(2, 5)]
    lam = diagonal(layers)
    ilam = diagonal([F(1, t) for t in layers])

    def sharp(a):
        return product(lam, a, ilam)

    results = dict(fixtures=0, zero_block_fixtures=0, local_frobenius_bounds=0,
                   failed_transpose_shortcuts=0, failed_commutation_shortcuts=0)
    for k in range(80):
        # Upper triangular whitening. Edges join adjacent layers only.
        j = diagonal([F(1, 2), F(1, 3), 1, 1, 1])
        q0 = diagonal([1]*5)
        for i in range(2):
            for r in range(i+2, i+4):
                q0[i][r] = rng.randrange(-4, 5)
        q = product(j, q0)
        u = [[x-y for x, y in zip(a, b)] for a, b in zip(q, j)]
        l = diagonal([F(rng.randrange(1, 5), 2) for _ in layers])
        p = product(transpose(q), l, q)
        h = product(transpose(q0), q0)

        # Symmetric monomial blocks, allowing dense inter-layer distances and zeros.
        v = diagonal([0]*5)
        weights = []
        for idx, block in enumerate(blocks):
            a, b = rng.sample(list(block), 2)
            v[a][b] = v[b][a] = rng.randrange(-5, 6) or 1
            for z in block:
                if z not in (a, b):
                    v[z][z] = rng.randrange(-5, 6)
            if k % 4 == idx:
                for z in block:
                    v[z] = [0]*5
            t = max(layers[z]*abs(x) for z in block for x in v[z])
            weights.extend([t]*len(block))
        results["zero_block_fixtures"] += 0 in weights
        t = diagonal(weights)
        lv = product(lam, v)
        contraction = [[F(x, w) if w else 0 for x in row]
                       for w, row in zip(weights, lv)]
        assert norm_upper(product(transpose(contraction), contraction)) <= 1
        assert product(t, contraction) == product(contraction, t) == lv
        sp = sharp(p)
        sq = sharp(q)
        sl = sharp(l)
        assert sp == product(sharp(transpose(q)), sl, sq)
        results["failed_transpose_shortcuts"] += sp != product(transpose(sq), sl, sq)
        x = product(lam, p, v, h)
        assert x == product(sp, lv, h)
        results["failed_commutation_shortcuts"] += x != product(sp, v, lam, h)

        def mass(a, block):
            return sum(weights[z]*a[i][z]**2 for i in block for z in range(5))
        for block in blocks:
            assert frob2([[x[i][z] for z in block] for i in block]) <= (
                mass(sp, block)*mass(h, block))
            results["local_frobenius_bounds"] += 1
        # Outer factor expansion uses only the Frobenius norm of U and the
        # operator norm of the right-hand product. No commutativity is used.
        right_norm2 = norm_upper(product(sq, t, transpose(sq)))
        assert mass(sp, range(5)) <= 2*norm_upper(sl)**2*(
            mass(sq, range(5)) + frob2(sharp(transpose(u)))*right_norm2)
        results["fixtures"] += 1
    assert min(results.values()) > 0
    return results


def scales():
    # All powers below are affine. The two endpoints check each inequality
    # throughout the closed interval. Strict absorption uses eta > 0.
    for eta in [F(0), F(1, 2)]:
        theta = eta/500
        p, b, rho = -5-eta, -2-eta/2, -3-eta/2
        assert b+rho == p and rho <= b and 2*rho <= p
        # Light noise, mixed quadratic terms, cubic term, light precision,
        # pure signal and the three terms of the one-sided estimate.
        for z in (1+b/2, 2+p/2, 3+rho, 4+p, 2+(1+p)/2,
                  4+1+p, 4+F(1,2)+p, 3+(1+rho+p)/2):
            assert z <= -eta/4
            assert z+4*theta <= -eta/8
        # Old quadratic estimate would grow instead of decaying.
        assert 2+rho/2 > 0
        # The anchor martingale must use predictable trimming.
        assert 1+rho/2 <= 0 and 1+rho > p/2
        # The degree-stratified one-sided product, large-class threshold.
        assert 1+(p+3)/2 == 2+(1+p)/2
        assert 4+eta/4+p <= -eta/2
        assert -eta/2+2*theta <= -eta/8
        # The common n p^(M+1) is factored out of sums over vertices.
        # Budget one full R for the dimension m.
        x1 = 1+2+eta/4+4*theta
        assert 1+2*theta+2+eta/4 <= x1
        assert 1+2+4*theta <= x1
        assert 2+theta+x1+p == -37*eta/50 <= -eta/2
        assert 2+5*theta <= 2+eta/4
        # Losing R^2 on both outer factors would break the maximum bound.
        assert 2+theta+x1+p+2 > -eta/2
        # Residual contraction, dyadic light classes, iteration count.
        assert 2+(1+p)/2 == -eta/2
        assert b/2 <= -1 and 1+p/2 <= -1
        assert -F(2, 5)*80 < 2*p
    return ["0", "1/2"]


def test_prefixes():
    from itertools import product as cartesian
    checked = 0
    for path in cartesian(range(-2, 3), repeat=6):
        m = peak = drift = 0
        for step in path:
            drift += peak*step
            m += step
            peak = max(peak, m)
            assert peak**2 <= 2*peak*m-2*drift
            checked += 1
    return checked


def trimmed():
    # Exact mixed coefficient identities. The actual heavy/light partition
    # depends on the final degrees. Trimming sees only the preceding prefix.
    rng = Random(23571)
    checked = wrong = 0
    for _ in range(120):
        n, limit = 10, 2
        edges = [(i, j, a) for i in range(5) for j in range(5, n)
                 for a in (0, 1)]
        rng.shuffle(edges)
        deg = [0]*n
        original = [diagonal([0]*n) for _ in range(2)]
        cut = [diagonal([0]*n) for _ in range(2)]
        for i, j, a in edges[:rng.randrange(6, 19)]:
            x = rng.choice([-2, -1, 1, 2])
            original[a][i][j] = original[a][j][i] = x
            if deg[i] < limit and deg[j] < limit:
                cut[a][i][j] = cut[a][j][i] = x
            deg[i] += 1
            deg[j] += 1
        heavy = [i for i in range(n) if deg[i] > limit]
        light = [i for i in range(n) if deg[i] <= limit]
        for a in (0, 1):
            for b in (0, 1):
                total = product(cut[b], original[a])
                for i in light:
                    for k in heavy:
                        actual = sum(original[b][i][j]*original[a][j][k]
                                     for j in light)
                        correction = sum(cut[b][i][j]*original[a][j][k]
                                         for j in heavy)
                        assert actual == total[i][k]-correction
                        checked += 1
                        wrong += actual != total[i][k]
    assert wrong > 0
    return dict(trimmed_identities=checked, omitted_heavy_correction_fails=wrong)


if __name__ == "__main__":
    print(json.dumps(dict(audit(), affine_endpoints=scales(),
                          maximal_prefixes=test_prefixes(), **trimmed()),
                     sort_keys=True))
