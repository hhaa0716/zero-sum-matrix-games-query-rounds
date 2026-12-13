"""Finite exact checks for the hypergeometric simulation and Gaussian oracle.

All arithmetic in the tests is integer or rational. The polynomial tests use
ordered words with multiplicities. The Gaussian tests enumerate design paths,
not a discretization of Gaussian integrals. No external packages are needed.
"""
from fractions import Fraction as F
from math import comb, factorial, prod
from functools import lru_cache
from itertools import product
import json


def value(p, t):
    out = F(0)
    for x in reversed(p):
        out = x + t*out
    return out


def word(n, a, b, j, k):
    """Polynomial for any particular k-word with j pluses after a,b signs."""
    p = [1]
    for s, used, add in [(1, a, j), (-1, b, k-j)]:
        for count in range(used, used+add):
            p = [(n-2*count)*x + s*n*y for x, y in zip(p+[0], [0]+p)]
    den = 2**k * prod(range(n-a-b-k+1, n-a-b+1))
    return [F(x, den) for x in p]


def inverse_heat(p, variance):
    # E[p(y+i sigma Z)] by the finite derivative expansion.
    q = [F(0)]*len(p)
    for j, v in enumerate(p):
        for h in range(j//2+1):
            q[j-2*h] += (v * (-variance)**h * factorial(j)
                          / (2**h * factorial(h) * factorial(j-2*h)))
    return q


def forward_heat(p, variance):
    # E[p(x+sigma Z)] using E[Y^(j+1)]=x E[Y^j]+j variance E[Y^(j-1)].
    moments = [[F(1)], [F(0), F(1)]]
    for j in range(1, len(p)-1):
        row = [F(0)]+moments[j]
        for h, x in enumerate(moments[j-1]):
            row[h] += j*variance*x
        moments.append(row)
    q = [F(0)]*len(p)
    for weight, row in zip(p, moments):
        for j, x in enumerate(row):
            q[j] += weight*x
    return q


@lru_cache(None)
def bernstein_map(k):
    # For x=(2u-1)/4, express x^i in the degree-k Bernstein basis on [0,1].
    return [[sum(F(comb(i, s)*(-1)**(i-s)*2**s*comb(h, s),
                   4**i*comb(k, s)) for s in range(min(i, h)+1))
             for i in range(k+1)] for h in range(k+1)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def heat_checks():
    counts = dict(words=0, polynomials=0, normalization=0,
                  bernstein_positive=0, uncorrected_bias=0)
    for n in (32, 65, 96):
        cutoff = n//8
        for old in sorted({0, cutoff//3, cutoff//2, cutoff-1}):
            for a in range(old+1):
                b = old-a
                for k in sorted({1, min(3, cutoff-old), cutoff-old}):
                    var = F(1, 100000*(k+8))
                    norm = [F(0)]*(k+1)
                    for j in range(k+1):
                        p = word(n, a, b, j, k)
                        q = inverse_heat(p, var)
                        assert forward_heat(q, var) == p
                        counts['uncorrected_bias'] += (forward_heat(p, var) != p)
                        for h in range(k+1):
                            norm[h] += comb(k, j)*q[h]
                        for row in bernstein_map(k):
                            # Certifies positivity on the entire safe interval.
                            assert dot(row, q) > 0
                            counts['bernstein_positive'] += 1
                        counts['words'] += comb(k, j)
                        counts['polynomials'] += 1
                    assert norm == [1]+[0]*k
                    counts['normalization'] += 1
    # Counterexamples to unrestricted precision, tail-free use and allowing
    # fractional counts up to a full row.
    assert value(inverse_heat(word(32, 0, 0, 2, 2), F(1)), F(0)) < 0
    assert value(inverse_heat(word(32, 0, 0, 0, 1), F(1, 1000)), F(2)) < 0
    assert value(word(8, 0, 0, 6, 6), F(1, 8)) < 0
    assert counts['uncorrected_bias'] > 0
    counts['negative_controls'] = 3
    return counts


def rounding_checks():
    out = dict(conditionals=0, count_laws=0, tail_bounds=0)
    for n in (24, 41, 64, 97):
        cutoff = n//8
        for v in range(-8, 9):
            mu = F(v, 64)
            c = n*(1+mu)/2
            rounded = int(c+F(1, 2))
            for r in range(cutoff):
                for plus in range(r+1):
                    p = F(rounded-plus, n-r)
                    q = (c-plus)/(n-r)
                    assert F(1, 4) <= min(p, q) <= max(p, q) <= F(3, 4)
                    assert (p-q)**2/(q*(1-q)) <= F(2, n**2)
                    out['conditionals'] += 1
            P = [F(comb(rounded, j)*comb(n-rounded, cutoff-j),
                   comb(n, cutoff)) for j in range(cutoff+1)]
            Q = [comb(cutoff, j)*value(word(n, 0, 0, j, cutoff), mu)
                 for j in range(cutoff+1)]
            assert min(Q) > 0 and sum(P) == sum(Q) == 1
            tv = sum(abs(p-q) for p, q in zip(P, Q))/2
            assert tv**2 <= F(cutoff, n*n)
            out['count_laws'] += 1
    # Safe-domain truncation: the l1 sum over complex polynomial words is
    # <= exp(2 k sigma (|G|+|Z|)). Cauchy-Schwarz outside |Y|<=1/4 gives
    # exponent 8*k^2*sigma^2 - 1/(256*sigma^2) for |mu|<=1/8.
    for k, ell in product((1, 2, 31, 1024, 10**7), (1, 10, 100, 10000)):
        var = F(1, 100000*(k+ell))
        assert 8*k*k*var - 1/(256*var) <= -390*ell
        # |slope / positive factor| <= 4, so the recursion costs <= 32k var.
        assert 32*k*var <= F(1, 2)
        out['tail_bounds'] += 1
    return out


def solve(A, b):
    """Independent exact batch covariance solve by pivoted elimination."""
    n = len(b)
    aug = [[F(x) for x in row]+[F(v)] for row, v in zip(A, b)]
    for i in range(n):
        j = next(j for j in range(i, n) if aug[j][i])
        aug[i], aug[j] = aug[j], aug[i]
        d = aug[i][i]
        aug[i] = [x/d for x in aug[i]]
        for j in range(n):
            if j != i:
                a = aug[j][i]
                aug[j] = [x-a*y for x, y in zip(aug[j], aug[i])]
    return [row[-1] for row in aug]


def gaussian_checks():
    # Two Walsh bases related by a bent sign modulation. Distinct rows have
    # correlations 0 or +/-sqrt(m). All queried row sets have size <=2
    # in the exact-revelation part, but noisy rows may repeat arbitrarily.
    m = 64
    H = []
    for bend, j in product((0, 1), range(3)):
        H.append([(-1)**((i & j).bit_count() +
                         bend*((i & (i >> 1) & 21).bit_count()))
                  for i in range(m)])
    G = [[F(dot(h, g)) for g in H] for h in H]
    assert max(abs(G[i][j]) for i in range(6) for j in range(i)) == 8
    nu2, scale = F(1, 7), F(2, 11)
    stats = dict(paths=0, nonorthogonal_exact=0, batch_identical=0,
                 noisy_after_revelation=0, exact_after_noisy=0,
                 naive_sum_rejected=0)

    def walk(index, path, S, C, d, info, history):
        if len(path) == 6:
            stats['paths'] += 1
            # The inverse of the full covariance must give exactly the
            # same information as the sum of conditional innovations.
            A = [[nu2*scale**2*G[i][j] +
                  (F(1, b) if h == k and b else 0)
                  for k, (j, _) in enumerate(path)]
                 for h, (i, b) in enumerate(path)]
            u = [scale*H[i][index] for i, _ in path]
            direct = dot(u, solve(A, u))
            assert direct == info
            stats['batch_identical'] += 1
            stats['naive_sum_rejected'] += int(
                info != sum(x*x/row[k] for k, (row, x) in enumerate(zip(A, u))))
            gram = [[G[i][j] for j in S] for i in S]
            rhs = [H[i][index] for i in S]
            w = solve(gram, rhs)
            P2 = dot(rhs, w)
            assert P2 <= F(2*len(S), m)
            hw = [H[i][index]-sum(G[i][j]*z for j, z in zip(S, w))
                  for i in range(len(H))]
            assert all(hw[i] == 0 for i in S) and max(map(abs, hw)) <= 2
            trial = P2/nu2 + scale**2*sum(b*hw[i]**2 for i, b in path)
            assert info <= trial <= F(2*len(S), m)/nu2 + 4*scale**2*sum(b for _, b in path)
            stats['nonorthogonal_exact'] += int(bool(G[S[0]][S[1]]))
            return
        # A depth-six adaptive decision tree. The bit on an edge represents
        # the sign of the previous observation; test both continuations.
        h = len(path)
        for bit in (0, 1):
            if not h and bit:
                continue
            if h == 0:
                i, b = 0, 3
            elif h == 1:
                i, b = (3 if bit else 0), 11
            elif h == 2:
                i, b = bit, 0
            elif h == 3:
                i, b = (S[0] if bit else 5), 19
            elif h == 4:
                i, b = (3 if bit else 2), 0
            else:
                i, b = (history+bit) % 6, 13
            assert b or i not in S
            stats['noisy_after_revelation'] += int(b and i in S)
            stats['exact_after_noisy'] += int(not b and any(j == i for j, _ in path))
            V = scale**2*C[i][i]+(F(1, b) if b else 0)
            assert V > 0
            d0 = scale*d[i]
            gains = [scale*row[i]/V for row in C]
            Cnew = [[x-a*scale*y for x, y in zip(row, C[i])]
                    for a, row in zip(gains, C)]
            dnew = [x-a*d0 for a, x in zip(gains, d)]
            if i in S:
                assert d0 == 0
            walk(index, path+[(i, b)], S if b else S+[i], Cnew, dnew,
                 info+d0**2/V, 2*history+bit)
    for j in (0, 1, 6, 27, 59, 63):
        walk(j, [], [], [[nu2*x for x in row] for row in G],
             [F(h[j]) for h in H], F(0), 0)
    assert min(stats.values()) > 0
    return stats


if __name__ == '__main__':
    print(json.dumps(dict(heat=heat_checks(), rounding=rounding_checks(),
                          gaussian=gaussian_checks()), sort_keys=True))
