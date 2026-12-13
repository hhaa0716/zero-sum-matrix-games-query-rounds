"""Exact finite checks for the diagonal scaling and the box saddle lift.

Run with python check_cut.py. Only the standard library is used.
These checks concern finite algebra, not the probabilistic estimates.
"""

from fractions import Fraction as F
from itertools import product
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mul(a, x):
    return [dot(row, x) for row in a]


def saddle_checks():
    # n=4 makes the payoff bound 1/sqrt(n) rational.
    n, rng = 4, Random(20261213)
    cases = changes = 0
    negative = [0, 0, 0, 0]
    for cap in (F(3, 2), F(2), F(3)):
        profiles = [[F(1)] * n, [cap, (4-cap)/2, (4-cap)/2, F(0)],
                    [F(0), F(4, 3), F(4, 3), F(4, 3)]]
        if cap == 2:
            profiles.append([cap, cap, F(0), F(0)])
        for x0, y0 in product(profiles, repeat=2):
            x, y = rng.sample(x0, n), rng.sample(y0, n)
            assert sum(x) == sum(y) == n and max(x + y) <= cap
            s, t = ([rng.choice((F(1), F(2, 3), F(3, 5))) for _ in range(n)]
                    for _ in range(2))
            assert max(sum(1 / u**2 for u in d) for d in (s, t)) <= 3*n
            z, w = [a/b for a, b in zip(x, s)], [a/b for a, b in zip(y, t)]
            # Construct a known equilibrium using prescribed payoff thresholds.
            val = F(rng.choice((-1, 1)), 4)
            h = [F((a == cap) - (a == 0), 9) for a in x]
            k = [F((a == 0) - (a == cap), 8) for a in y]
            p, q = val - dot(x, h)/n, val - dot(y, k)/n
            a, b = rng.randrange(n), rng.randrange(n)
            m = [[(p + h[i] + q + k[j] - val)/n
                  + ((i == a) - x[a]/n) * ((j == b) - y[b]/n)/7
                  for j in range(n)] for i in range(n)]
            assert max(abs(c) for row in m for c in row) <= F(1, 2)
            assert mul(m, y) == [p + c for c in h]
            assert mul(zip(*m), x) == [q + c for c in k]
            assert max(abs(p), abs(q)) <= 2
            # U,V are the first two coordinate columns; Sigma is diagonal.
            sig = (F(2, 3), F(3, 5))
            r = [[s[i]*m[i][j]*t[j] - (sig[i] if i == j < 2 else 0)
                  for j in range(n)] for i in range(n)]
            u, v = z[:2], w[:2]
            lam, mu = [a*b for a, b in zip(sig, v)], [a*b for a, b in zip(sig, u)]

            def payoff(zz=z, ww=w, uu=u, vv=v, ll=lam, mm=mu, alpha=-p, zeta=-q):
                aux = sum(sig[i]*uu[i]*vv[i] + ll[i]*(zz[i]-uu[i])
                          + mm[i]*(ww[i]-vv[i]) for i in range(2))
                return ((dot(zz, mul(r, ww)) + aux)/n
                        + alpha*(dot(s, zz)/n-1) + zeta*(dot(t, ww)/n-1))

            assert payoff() == val
            cases += 1
            # At the saddle the auxiliary and mass variables of either player
            # have zero coefficient. Test this using unrelated values.
            assert payoff(uu=[-1, 1], mm=[-1, 1], zeta=-2) == val
            assert payoff(vv=[1, -1], ll=[1, -1], alpha=2) == val
            for weights in product((0, cap), repeat=n):
                zz = [a/b for a, b in zip(weights, s)]
                ww = [a/b for a, b in zip(weights, t)]
                assert payoff(zz=zz) <= val <= payoff(ww=ww)
                changes += 2
                negative[0] += payoff(zz=zz, alpha=p) > val
                negative[1] += payoff(ww=ww, zeta=q) < val
                negative[2] += payoff(zz=zz, ll=[-a for a in lam]) > val
                negative[3] += payoff(ww=ww, mm=[-a for a in mu]) < val
    assert min(negative) > 0
    print(f"{cases} rational saddles, {changes} vertex inequalities, "
          f"violations after flipping each multiplier: {negative}")


def walsh(i, j):
    return 1 - 2*((i & j).bit_count() % 2)


def block_checks():
    # The most significant bits index H_(r/2). The two low bits
    # select a sign in the balanced 2 by 2 factor.
    def balanced(i, j):
        return walsh(i//2, j//2) * (-1 if (i ^ j) & 1 else 1)

    n = 256
    full = [[balanced(i, j) for j in range(n)] for i in range(n)]
    k, copies = 64, 16
    block = [[balanced(i//copies, j//copies) for j in range(k)] for i in range(k)]
    replaced = [row[:] for row in full]
    for i in range(k):
        replaced[i][:k] = block[i]
    assert all(sum(row) == 0 for row in replaced)
    assert all(sum(col) == 0 for col in zip(*replaced))
    # The full balanced matrix has n/2 independent rows of squared
    # length n, each accompanied by its negative.
    assert all(dot(full[i], full[j]) == (i == j)*n
               for i in range(0, n, 2) for j in range(0, n, 2))
    assert all(a == -b for u, v in zip(full[::2], full[1::2]) for a, b in zip(u, v))
    # In the planted block each independent row occurs 2*copies times
    # up to sign. Check the entire Gram matrix.
    for i, j in product(range(k), repeat=2):
        a, b = i//copies, j//copies
        expected = (a//2 == b//2)*k*(-1)**(a+b)
        assert dot(block[i], block[j]) == expected
    assert 2*copies*k == 8*n
    # The larger examples only use scalar counts. Squared singular
    # values and all sums after removing the common sqrt(2) are rational.
    count = 0
    for m in range(1, 17):
        n, occupied, weighted, cut = 2**(6*m+2), 0, 0, 0
        for j in range(1, m+1):
            size, r, copies = n//4**j, n//64**j, 16**j
            assert r >= 4 and r % 2 == 0 and r*copies == size
            assert 2*copies*size == 2*4**j*n
            assert (r//2)*2*copies*size == size**2
            occupied += size
            weighted += size*(2**j-1)
            cut += size*2**j
            count += 1
        assert occupied < n and n+weighted < 2*n and cut < n
    print(f"n=256 exact binary matrix and Gram checks, {count} block identities")


if __name__ == "__main__":
    saddle_checks()
    block_checks()
