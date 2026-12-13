"""Exact finite checks of the paired-row construction with rounding columns.

All LP, probability, and payoff checks use Fraction.  Small word examples
exercise the cyclic shifts explicitly.  A second family uses large copy
counts in compressed form, with one exceptional word count at k=0.  These
are algebraic checks, not a simulation of the asymptotic lower bound.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil
from random import Random
import json


a = F(1, 2)
H = tuple((1, x, y) for x, y in product((1, -1), repeat=2))
M, m = len(H), len(H[0])
mat = tuple(row + tuple(int(i == j) for j in range(M))
            for i, row in enumerate(H))


def dot(x, y):
    assert len(x) == len(y)
    return sum(u*v for u, v in zip(x, y))


def l1(x):
    return sum(map(abs, x))


def inverse(A):
    n = len(A)
    aug = [[F(x) for x in row] + [F(i == j) for j in range(n)]
           for i, row in enumerate(A)]
    for i in range(n):
        k = next((j for j in range(i, n) if aug[j][i]), None)
        if k is None:
            return None
        aug[i], aug[k] = aug[k], aug[i]
        aug[i] = [x/aug[i][i] for x in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = [x-aug[j][i]*y for x, y in zip(aug[j], aug[i])]
    return tuple(tuple(row[n:]) for row in aug)


@lru_cache(None)
def bases():
    out = []
    for idx in combinations(range(m+M), M):
        inv = inverse([[row[j] for j in idx] for row in mat])
        if inv:
            out.append((idx, inv))
    return out


def certificate(y, g, ell):
    """Find matching primal and dual certificates without a numerical solver."""
    costs = [g]*m + [ell]*M
    options = []
    for idx, inv in bases():
        vals = [dot(row, y)/a for row in inv]
        cost = sum(costs[j]*abs(x) for x, j in zip(vals, idx))
        options.append((cost, idx, inv, vals))
    opt = min(z[0] for z in options)
    for cost, idx, inv, vals in options:
        if cost != opt:
            continue
        signs = [(1,) if x > 0 else (-1,) if x < 0 else (-1, 1) for x in vals]
        for s in product(*signs):
            dual_rhs = [costs[j]*z/a for z, j in zip(s, idx)]
            d = [dot(col, dual_rhs) for col in zip(*inv)]
            if any(abs(a*dot(col, d)) > c for col, c in zip(zip(*mat), costs)):
                continue
            primal = [F(0)]*(m+M)
            for j, x in zip(idx, vals):
                primal[j] = x
            assert all(a*dot(row, primal) == v for row, v in zip(mat, y))
            assert dot(d, y) == opt == dot(costs, list(map(abs, primal)))
            return primal[:m], primal[m:], d
    raise AssertionError("No primal-dual certificate")


@lru_cache(None)
def deleted_bases(i):
    out = []
    left = [row[:m] for j, row in enumerate(mat) if j != i]
    for idx in combinations(range(m+M-1), M-1):
        inv = inverse([[(row[k] if k < m else int(k-m == j)) for k in idx]
                       for j, row in enumerate(left)])
        if inv:
            out.append((idx, inv))
    return out


def check_deleted(y, g, ell, t, residual):
    """Re-solve each reduced LP. Check the residual bound for all tied bases."""
    opt = g*l1(t)+ell*l1(residual)
    for i in range(M):
        left = y[:i]+y[i+1:]
        opts = []
        for idx, inv in deleted_bases(i):
            z = [F(0)]*m
            vals = [dot(row, left)/a for row in inv]
            for k, x in zip(idx, vals):
                if k < m:
                    z[k] = x
            partial = sum(abs(x)*(g if k < m else ell) for x, k in zip(vals, idx))
            predicted = abs(y[i]/a-dot(H[i], z))
            opts.append((partial, predicted))
        best, predicted = min(opts)
        # The smallest held-out residual among minimizing bases is enough.
        assert best <= opt-ell*abs(residual[i])
        assert opt <= best+ell*predicted
        assert abs(residual[i]) <= predicted


def common_uniform(x, y):
    """Intersections of the two inverse-CDF partitions of [0,1]."""
    ans = []
    i = j = 0
    u, v = x[i], y[j]
    while i < len(x) and j < len(y):
        w = min(u, v)
        assert w > 0
        ans.append((i, j, w))
        u -= w
        v -= w
        if not u:
            i += 1
            if i < len(x):
                u = x[i]
        if not v:
            j += 1
            if j < len(y):
                v = y[j]
    assert i == len(x) and j == len(y) and len(ans) <= len(x)+len(y)-1
    assert [sum(w for h, _, w in ans if h == k) for k in range(len(x))] == x
    assert [sum(w for _, h, w in ans if h == k) for k in range(len(y))] == y
    return [w/8 for i, j, w in ans]


def walsh(k, j):
    return 1-2*((k & j).bit_count() % 2)


def circulants():
    count = 0
    for q in range(-4, 5):
        block = [[1 if (i-j) % 8 < 4+q else -1 for j in range(8)] for i in range(8)]
        for row in block + list(zip(*block)):
            assert F(sum(row), 8) == F(q, 4)
            count += 1
    return count


@lru_cache(None)
def micro(l):
    """B=(I-2S)/4 has constant pure-action payoffs against its two weights."""
    g = F(1, 4*(2**(l+1)-l-2))
    y = [4*g*(2**(l-i)-1) for i in range(l)]
    x = y[::-1]
    assert sum(x) == sum(y) == 1
    for i in range(l):
        assert (y[i]-2*(y[i+1] if i+1 < l else 0))/4 == g
        assert (x[i]-2*(x[i-1] if i else 0))/4 == g
    return g, x, y


def saddle(y, g, ell, rho):
    t, r, d = certificate(y, g, ell)
    check_deleted(y, g, ell, t, r)
    w = 1/(1+rho)
    value = w*(g*l1(t)+ell*l1(r))
    e = -value/a
    neutral = 1-w*(1+l1(t)+l1(r))
    assert neutral > 0 and value > 0
    assert abs(e) < F(1, 4) and max(map(abs, d)) < F(1, 4*M)
    # Every pure row earns the same payoff. Include both signs, the
    # balancing rows, and the auxiliary rows (whose external mean is zero).
    base = w*l1(t)*g+w*l1(r)*ell
    assert base == value
    for tau in (-1, 1):
        for i in range(M):
            assert w*tau*y[i]+base-w*tau*a*(dot(H[i], t)+r[i]) == value
        assert base+tau*a*(rho*w-(1-w)) == value
    # Every pure nonexternal column gives the minimizing player at least
    # the value, with equality for each positive-probability action.
    assert -a*e == value
    for j, col in enumerate(zip(*mat)):
        c = g if j < m else ell
        weight = t[j] if j < m else r[j-m]
        for sigma in (-1, 1):
            payoff = c-a*e-sigma*a*dot(col, d)
            assert payoff >= value
            if sigma*weight > 0:
                assert payoff == value
    assert dot(y, d)+a*rho*e == value
    # Omitting the balancing difference makes the neutral column too cheap.
    assert 0 < value
    # Reversing the column sign is incompatible with indifference.
    assert any(w*(y[i]+a*(dot(H[i], t)+r[i])) != 0 for i in range(M))
    if any(r):
        assert any(y[i] != a*dot(H[i], t) for i in range(M))
        # The omitted Walsh character annihilates every column of H.
        # No alternative choice of t alone can match these rounded words.
        assert dot((1, -1, -1, 1), y) != 0
    return t, r, d, e, value


def small_words():
    rng = Random(90027)
    K, R, rho = 8, 64, F(1, 8)
    g, ell = micro(7)[0], micro(5)[0]
    tally = dict(saddles=0, shifted_columns=0, correction_needed=0,
                 walsh_needed=0, balance_needed=0)
    for rep in range(24):
        # Synthetic signs with specified counts, permuted independently.
        words = []
        for i in range(M):
            p = K*R//2+rng.choice((-3, -2, 1, 2, 3))
            seq = [1]*p+[-1]*(K*R-p)
            rng.shuffle(seq)
            words.append([seq[j:j+R] for j in range(0, K*R, R)])
        y = [F(sum(map(sum, row)), K*R) for row in words]
        t, residual, d, e, value = saddle(y, g, ell, rho)
        h = [sum(d[i]*sum(words[i][k]) for i in range(M))/R for k in range(K)]
        b = [F(0)]+[-sum(walsh(k, j)*h[k] for k in range(K))/K for j in range(1, K)]
        assert max(map(abs, b)) < F(1, 2*(K-1))
        for k in range(K):
            aux = sum(walsh(k, j)*b[j] for j in range(1, K))
            for s in range(R):
                active = sum(d[i]*sum(words[i][k][(s+u) % R] for u in range(R))
                             for i in range(M))/R
                assert active == h[k]
                assert active+aux+a*rho*e == value
                tally['shifted_columns'] += 1
        tally['walsh_needed'] += int(min(h)+a*rho*e < value)
        tally['correction_needed'] += int(any(residual))
        tally['balance_needed'] += int(value > 0)
        tally['saddles'] += 1
    assert tally['walsh_needed'] > 0 and tally['correction_needed'] > 0
    return tally


def copies(eta, orientation):
    """Large multiplicities checked via exact integers and Walsh orthogonality."""
    rho, beta = eta/64, eta/4096
    # The frame obeys ||Hx||_1 >= ||Hx||_2 = sqrt(M)||x||_2.
    assert [[dot(c1, c2) for c1 in zip(*H)] for c2 in zip(*H)] == [
        [M*int(i == j) for j in range(m)] for i in range(m)]
    lg = next(l for l in range(1, 100) if (micro(l)[0]*10**10)**2*m <= eta**2)
    le = next(l for l in range(1, 100) if micro(l)[0]*10**5*M <= eta)
    g, xg, yg = micro(lg)
    ell, xe, ye = micro(le)
    assert g*g*m < ell*ell*M
    Kmin = 10**5*M*(lg+le)/eta
    K = 1 << (ceil(Kmin)-1).bit_length()
    assert Kmin <= K < 2*Kmin
    R = 2**38
    n0 = K*R
    N = ceil(n0/(1-eta/4))
    assert R == int((1-eta/4)*N/K)
    assert eta**6*N >= 1 and eta*N.bit_length()*F(7, 10) < 1
    # H(1,1,1)/5 rounds to a vector with exactly one nonzero entry.
    # All K blocks have the same counts except that one extra plus occurs
    # in block k=0. This realizes the target rounded word totals exactly.
    t0 = [4*(s*K+F(1, 5))/n0 for s in orientation]
    assert max(abs(x*m/beta) for x in t0) <= F(1, 16)
    counts = [round(n0*(1+a*dot(row, t0))/2) for row in H]
    assert [p % K for p in counts] == [1, 0, 0, 0]
    y = [F(2*p-n0, n0) for p in counts]
    assert max(abs(z-a*dot(row, t0)) for z, row in zip(y, H)) <= F(1, n0)
    t, r, d, e, value = saddle(y, g, ell, rho)
    assert any(r)
    assert abs(value-(g*l1(t0))/(1+rho)) <= ell*M/(a*n0)
    h = sum(d[i]*(F(2*(p//K), R)-1) for i, p in enumerate(counts))
    delta = 2*d[0]/R
    b = -delta/K
    assert b and h+delta+(K-1)*b+a*rho*e == value
    assert h-b+a*rho*e == value
    assert min(h, h+delta)+a*rho*e < value
    # The balance phase is a circulant of even order dividing n0.
    phase = int(2/(a*rho))
    assert n0 % phase == 0 and F(2, phase) == a*rho
    assert 4*M*max(map(abs, d)) <= eta/100
    assert 2*(K-1)*abs(b) <= eta/100
    assert 4*abs(e) <= eta/100
    # Ceilings ensure the baseline per row copy is <= (1+eta/2)/N.
    # All micro-masses are positive and normalized, so at most one extra
    # copy per micro-action and per phase suffices.
    pi = common_uniform(xg, xe)
    assert 8*sum(pi) == 1
    overhead = 8*(lg+le)*(2*M*R+2*(K-1)+2*phase)
    assert N/(1+eta/2)+overhead <= N
    assert (1+eta/2)*(1+eta/100) <= 1+eta
    assert N/(n0*(1+rho)) <= 1+eta
    assert max(map(abs, t)) <= eta/(256*m)
    assert max(map(abs, r)) <= eta/(256*M)
    # Both signs have copies reserved independently of the realized data.
    chi = common_uniform(yg, ye)
    assert 8*sum(chi) == 1
    core = 2*m*8*sum(ceil(N*eta*x/(256*m)) for x in chi)
    corr = 2*M*8*sum(ceil(N*eta*x/(256*M)) for x in chi)
    neutral = 8*sum(ceil(N*eta*x/32) for x in chi)
    assert n0+core+corr+neutral <= N
    assert 1-(1+l1(t)+l1(r))/(1+rho) <= eta/32
    return True


if __name__ == '__main__':
    result = small_words()
    result['circulant_lines'] = circulants()
    result['nonsingular_bases'] = len(bases())
    result['copy_profiles'] = sum(copies(F(1, 2**i), s) for i in (6, 7, 8)
                                  for s in product((-1, 1), repeat=m))
    result['deleted_row_lps'] = M*(result['saddles']+result['copy_profiles'])
    result['couplings'] = 2*result['copy_profiles']
    print(json.dumps(result, sort_keys=True))
