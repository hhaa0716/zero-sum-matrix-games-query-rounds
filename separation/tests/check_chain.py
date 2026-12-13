"""Exact finite checks of the hidden chain and the coefficient split in (L5).

Python 3.11+, standard library. Integer matrices store coefficients after
clearing denominators. The three-node rule only integrates moments through
degree five. This is no test of the uniform probabilistic bounds in (L5).
"""
from fractions import Fraction as Q
from itertools import product
import json
from math import ceil, log, pi, sqrt


def game():
    # Check every column block on moderate chains and the endpoints and
    # interior on two lengths chosen by the theorem. Only adjacent V blocks
    # can contribute in a given column, even on the longest chain.
    exact = wrong_weight = wrong_link = weak = 0
    for d in (1, 2, 5, 17, 101, 257, 2*10**6, 10**9):
        m = d+1
        cols = range(m) if d < 1000 else (0, 1, d//2, d-1, d)
        for s, u in product(cols, (-2, Q(-1, 3), 0, 1, Q(7, 4))):
            anchor = 8-8*m*u*(s == 0)
            active = [j for j in (s, s+1) if 1 <= j <= d]
            links = [8*m*u*((s == j-1)-(s == j)) for j in active]
            end = -Q(5, m)+6*u*(s == d)
            weight = Q(8*m, 6)
            total = anchor+sum(links)+weight*end
            assert total/(m+weight) == Q(4, 7*m)
            wrong_weight += (anchor+sum(links)+end)/(m+1) != Q(4, 7*m)
            wrong_link += (total-2*links[0])/(m+weight) != Q(4, 7*m)
            exact += 1
        # Uniform weak mixture, with the average in each U block exactly 1.
        for v, b in product((-4, Q(3, 2), 7), (-5, 0, 4, 5)):
            assert Q((8-8*m)+8*(m-1), m) == 0
            assert Q(8*m*v-8*m*v, m) == 0
            assert -Q(5, m)+Q(b, m) <= 0 < -Q(5, m)+Q(6, m)
            weak += 1
        assert Q(3*m*10**4*m*m, 4*10**7*m**3) < Q(1, 96)
    assert min(wrong_weight, wrong_link) > 0
    assert 4/(7*sqrt(2*pi)) > .21 and -20*log(.51) > 13
    for alpha in (Q(1, 2), Q(".18"), Q(".01"), Q(".001")):
        M, d = ceil(4/alpha), ceil(10**6/alpha)
        assert M*alpha >= 4 and 48*M < 1000*M < d
    return dict(strong=exact, weak=weak, equal_weights=wrong_weight, flipped_link=wrong_link)


# Six coordinates on four layers. Each active address is a fresh undirected
# edge. A noise of x/24 and variance delta/24^2 gives integral 24^r P_r.
LAYERS = (0, 1, 1, 2, 2, 3)
N, R = len(LAYERS), 8
I = range(N)
ZERO = (0,)*(N*N)
ID = tuple(int(i == j) for i in I for j in I)


def combine(*terms):
    return tuple(sum(c*a[k] for c, a in terms) for k in range(N*N))


def bridge(a, b, edge):
    # a E b, where E swaps the endpoints and vanishes elsewhere.
    i, j = edge
    return tuple(a[s*N+i]*b[j*N+t]+a[s*N+j]*b[i*N+t] for s in I for t in I)


def coefficients(prefix, fresh=None):
    # Direct recursion P_r = Z P_(r-1) - D P_(r-2), with a second formal
    # variable scaling only the new noise and its variance by u and u^2.
    # The returned [r][w] coefficient has degree r in z and degree w in u.
    entries = [(e, x, delta, 0) for e, x, delta in prefix]
    if fresh is not None:
        entries.append((*fresh, 1))
    out = [[ID]]
    for r in range(1, R+1):
        row = []
        for w in range(r+1 if fresh else 1):
            a = [0]*(N*N)
            for (i, j), x, delta, u in entries:
                prev = out[r-1][w-u] if 0 <= w-u < len(out[r-1]) else ZERO
                prev2 = out[r-2][w-2*u] if r >= 2 and 0 <= w-2*u < len(out[r-2]) else ZERO
                for k in I:
                    s, t = i*N+k, j*N+k
                    a[s] += x*prev[t]-delta*prev2[s]
                    a[t] += x*prev[s]-delta*prev2[t]
            row.append(tuple(a))
        out.append(row)
    return out


def check_edge(prefix, e, scale):
    old = [a[0] for a in coefficients(prefix)]
    delta = 3*scale*scale
    # Independently convolve G E G and G E G E G. Restrict the middle
    # degree to positive indices for G E (G-I) E G.
    one, two, middle = [], [], []
    for r in range(R):
        one.append(combine(*[(1, bridge(old[i], old[r-i], e)) for i in range(r+1)]))
        two.append(combine(*[(1, bridge(one[i], old[r-i], e)) for i in range(r+1)]))
        middle.append(combine(*[(1, bridge(bridge(old[i], old[j], e), old[r-i-j], e))
                                for i in range(r+1) for j in range(1, r-i+1)]))
    assert middle[0] == ZERO
    # Exact Gaussian moments of orders 0,...,5 at nodes x = 0,+/-3*scale.
    nodes = [(-3*scale, 1), (0, 4), (3*scale, 1)]
    for k, moment in enumerate((1, 0, delta, 0, 3*delta**2, 0)):
        assert sum(weight*x**k for x, weight in nodes) == 6*moment
    bad_middle = bad_drift = bad_high = checked = 0
    means = [ZERO]*(R+1)
    for x, weight in nodes:
        fresh = e, x, delta
        new = coefficients(prefix+[fresh])
        tagged = coefficients(prefix, fresh)
        for r in range(1, R+1):
            assert tagged[r][0] == old[r]
            assert combine(*[(1, a) for a in tagged[r]]) == new[r][0]
            linear = combine((x, one[r-1]))
            assert tagged[r][1] == linear
            square = correction = ZERO
            if r >= 2:
                square = combine((x*x-delta, two[r-2]))
                correction = combine((delta, middle[r-2]))
                assert tagged[r][2] == combine((1, square), (1, correction))
                bad_middle += tagged[r][2] != square
                bad_drift += tagged[r][2] != combine((x*x, two[r-2]))
            higher = combine(*[(1, a) for a in tagged[r][3:]])
            bad_high += higher != ZERO
            assert combine((1, new[r][0]), (-1, old[r])) == combine(
                (1, linear), (1, square), (1, correction), (1, higher))
            means[r] = combine((1, means[r]), (weight, linear), (weight, square))
            assert all(not new[r][0][i*N+j] or abs(LAYERS[i]-LAYERS[j]) <= r
                       for i in I for j in I)
            checked += 1
    assert all(a == ZERO for a in means)
    return checked, bad_middle, bad_drift, bad_high


def updates():
    totals = [0]*4
    for seed in (0, 1, 2):
        unread = [(i, j) for i in I for j in I if LAYERS[j]-LAYERS[i] == 1]
        prefix = []
        while unread:
            # Edge choice is a function of past values only. Check all
            # three possible fresh values before extending one branch.
            pos = (seed+sum((i+1)*x for i, (_, x, _) in enumerate(prefix))) % len(unread)
            edge = unread.pop(pos)
            scale = 1+(sum(edge) % 2)
            checks = check_edge(prefix, edge, scale)
            totals = [a+b for a, b in zip(totals, checks, strict=True)]
            x = 3*scale*((len(prefix)+seed) % 3-1)
            prefix.append((edge, x, 3*scale*scale))
    assert min(totals) > 0
    return dict(matrix_coefficients=totals[0], omit_middle=totals[1],
                omit_compensator=totals[2], omit_higher=totals[3])


def inverse(matrix):
    m = range(len(matrix))
    aug = [list(map(Q, row))+[Q(i == j) for j in m] for i, row in enumerate(matrix)]
    for i in m:
        pivot = aug[i][i]
        assert pivot > 0
        aug[i] = [z/pivot for z in aug[i]]
        for j in m:
            if i != j:
                aug[j] = [x-aug[j][i]*y for x, y in zip(aug[j], aug[i], strict=True)]
    return [row[len(matrix):] for row in aug]


def posterior():
    # Exact pointwise cancellations behind (L7), before taking expectations.
    # A four-layer path with one active coordinate per layer, n=7, p=2/49.
    ids = range(4)
    dot = lambda a, b: sum(x*y for x, y in zip(a, b, strict=True))
    mv = lambda A, x: [dot(row, x) for row in A]
    D = [[Q((1+(i+j) % 3)*(abs(i-j) == 1), 49) for j in ids] for i in ids]
    h = [Q(1, 3), 0, 0, 0]
    g = [0, 0, 2, 0]
    E = [Q(1, 5), 0, 0, 0]
    cases = bad_mean = bad_sign = clipped = 0
    for sign in (-1, 1):
        A = [[Q(sign*(1+i+j)*(abs(i-j) == 1), 28) for j in ids] for i in ids]
        H = [[(1+sum(D[i])+E[i])*(i == j)-A[i][j] for j in ids] for i in ids]
        v0 = mv(inverse(H), g)
        v = [max(Q(-1, 4), min(Q(1, 4), z)) for z in v0]
        diff = [v[i]-v0[i] for i in ids]
        trial = 2*dot(v, g)-dot(v, mv(H, v))
        assert trial == dot(v0, g)-dot(diff, mv(H, diff))
        clipped += trial != dot(v0, g)
        delta = [Q()]*4
        for _ in range(3):
            K = [[H[i][j]+delta[i]*(i == j) for j in ids] for i in ids]
            inv = inverse(K)
            mu = mv(inv, h)
            nxt = mv(D, [inv[j][j]-1+mu[j]**2 for j in ids])
            for u in ((1, -2, 0, 3), (Q(3, 2), 1, -1, Q(-1, 2))):
                f = mv(D, [z*z-1 for z in u])
                residual = [-u[j]*(f[j]-delta[j]) for j in ids]
                gradient = [h[j]+dot(A[j], u)-u[j]*(1+E[j]+dot(D[j], [x*x for x in u]))
                            for j in ids]
                for i in ids:
                    degree = sum(z > 0 for z in D[i])
                    root = Q(2+degree, 7)
                    assert root*root == Q(degree, 7)+Q(2, 49)
                    P = [z/root for z in D[i]]
                    tr = sum(P[j]*inv[j][j] for j in ids)
                    y = sum(P[j]*(u[j]**2-mu[j]**2) for j in ids)-tr
                    assert y == (f[i]-nxt[i])/root
                    field = mv(inv, [P[j]*(u[j]+mu[j]) for j in ids])
                    rhs = dot(residual, field)-y
                    assert tr+dot(gradient, field) == rhs
                    bad_mean += y != sum(P[j]*u[j]**2 for j in ids)-tr
                    bad_sign += tr+dot(gradient, field) != -dot(residual, field)-y
                    cases += 1
            delta = nxt
    assert min(bad_mean, bad_sign, clipped) > 0
    # Worst conjugation loss in (L6) on each bandwidth interval is
    # attained at the right endpoint. Distances beyond 48M lose nothing.
    for M in (8, 40, 4000):
        worst = min(1000*j-min(1000*M, 48*(j+1)) for j in range(M+1))
        assert -50 <= worst < -40
    return dict(diagonal_forms=cases, omit_mean=bad_mean, wrong_residual=bad_sign,
                omit_clipping_loss=clipped)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    print(json.dumps(dict(game=game(), L5=updates(), posterior=posterior()), sort_keys=True))
