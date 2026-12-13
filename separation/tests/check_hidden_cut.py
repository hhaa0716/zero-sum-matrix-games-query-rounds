"""Finite exact checks of the heavy-action lift, filtering, and line deletion.

Run with python check_hidden_cut.py. Uses only the standard library.
The asymptotic graph and concentration estimates are outside this test.
"""

from fractions import Fraction as F
from itertools import product
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mv(m, y):
    return [dot(row, y) for row in m]


def deletion():
    tested = protected = reversed_errors = 0
    for a, b in product(range(1, 4), repeat=2):
        for flat in product((0, 1), repeat=a*b):
            # A one denotes an entry at or above the threshold.
            rows = [flat[i*b:(i+1)*b] for i in range(a)]
            cols = list(zip(*rows))
            high = [i for i in range(a) if all(rows[i])]
            low = [j for j in range(b) if not any(cols[j])]
            assert not (high and low)
            expected = F(0)
            for row in rows:
                remaining = [j for j, bit in enumerate(row) if bit == 0]
                assert set(low) <= set(remaining)
                expected += F(a*len(remaining), 2*a)
                reversed_errors += len(set(low) & set(remaining))
            for col in cols:
                remaining = [i for i, bit in enumerate(col) if bit == 1]
                assert set(high) <= set(remaining)
                expected += F(b*len(remaining), 2*b)
                reversed_errors += len(set(high) & set(remaining))
            assert expected == F(a*b, 2)
            protected += bool(high or low)
            tested += 1
    assert reversed_errors
    print(f"{tested} threshold tables, {protected} with a protected line, "
          f"{reversed_errors} protected-line losses under reversed deletion")


def bisection():
    leaves = 0
    rho = F(1, 32)
    for offset in range(-128, 129):
        h = F(offset, 64)
        todo = [(F(-2), F(2))]
        while todo:
            lo, hi = todo.pop()
            assert lo-5*rho <= h <= hi+5*rho
            if hi-lo <= rho:
                assert max(abs(lo-h), abs(hi-h)) <= 6*rho
                leaves += 1
                continue
            mid = (lo+hi)/2
            if mid <= h+5*rho:
                todo.append((mid, hi))
            if mid > h-5*rho:
                todo.append((lo, mid))
    print(f"{leaves} bisection leaves including all allowed ambiguous answers")


def lift():
    rng = Random(13122026)
    n, cap, sigma = 4, F(3, 2), F(3, 7)
    profiles = [(4, 0, 0, 0), (3, 1, 0, 0), (2, 2, 0, 0),
                (2, 1, 1, 0), (1, 1, 1, 1)]
    instances = inequalities = dropped = wrong_sign = 0

    def split(x, s):
        p = [F(a, n) if a > cap else F(0) for a in x]
        z = [(a-n*b)/c for a, b, c in zip(x, p, s)]
        assert sum(a > 0 for a in p) <= 2
        assert sum(p)+dot(s, z)/n == 1
        return p, z

    def competitor(s, bits):
        sparse = [F(0)]*n
        a, b = rng.sample(range(n), 2)
        sparse[a], sparse[b] = F(rng.randrange(3), 4), F(rng.randrange(3), 4)
        z = [cap*bit/c for bit, c in zip(bits, s)]
        return sparse, z, F(-1), -sigma, F(2)

    for xx, yy in product(profiles, repeat=2):
        x, y = rng.sample(xx, n), rng.sample(yy, n)
        s, t = ([rng.choice((F(1), F(2, 3), F(3, 5))) for _ in range(n)]
                for _ in range(2))
        p, z = split(x, s)
        q, w = split(y, t)
        h = rng.choice((F(-1, 3), F(1, 3)))
        a, b = rng.randrange(n), rng.randrange(n)
        m = [[(h - F(x[i] == 0, 4) + F(y[j] == 0, 5))/n
              + ((i == a) - F(x[a], n))*((j == b) - F(y[b], n))/7
              for j in range(n)] for i in range(n)]
        assert max(abs(c) for row in m for c in row) <= F(1, 2)
        assert max(mv(m, y)) == h == min(mv(zip(*m), x))
        # One singular pair (e_0,e_1) in the outer game.
        residual = [[s[i]*m[i][j]*t[j] - sigma*(i == 0 and j == 1)
                     for j in range(n)] for i in range(n)]
        row = p, z, z[0], sigma*z[0], -h
        col = q, w, w[1], sigma*w[1], -h

        def payoff(left, right):
            pp, zz, u, mu, zeta = left
            qq, ww, v, lam, alpha = right
            mq, mtp = mv(m, qq), mv(zip(*m), pp)
            f = [lam*(i == 0) + s[i]*(alpha+n*mq[i]) for i in range(n)]
            g = [mu*(j == 1) + t[j]*(zeta+n*mtp[j]) for j in range(n)]
            aux = (sigma*u*v-lam*u-mu*v)/n
            mass = alpha*(sum(pp)-1) + zeta*(sum(qq)-1)
            inner = (dot(zz, mv(residual, ww))+dot(f, zz)+dot(g, ww))/n
            direct = n*dot(pp, mq)
            return direct + aux + mass + inner

        assert payoff(row, col) == h
        dropped += payoff(row, col)-n*dot(p, mv(m, q)) != h
        instances += 1
        for bits in product((0, 1), repeat=n):
            r, c = competitor(s, bits), competitor(t, bits)
            assert payoff(r, col) <= h <= payoff(row, c)
            wrong_sign += payoff(r, col[:-1]+(h,)) > h
            wrong_sign += payoff(row[:-1]+(h,), c) < h
            inequalities += 2
    assert dropped and wrong_sign
    print(f"{instances} rational hidden-action saddles, {inequalities} inequalities, "
          f"{dropped} failures without direct term, {wrong_sign} with wrong sign")


def filtering():
    # Inclusion probabilities for two independent rows with a shared
    # column support. Enumerate all masks at retention probability 1/2.
    def phi(f, limit):
        x = min(max(3*f, F(0)), limit)
        return f*x - x*x/6

    trials = 0
    for k, scale, center in product((1, 2, 3), (F(1), F(2, 3)), (F(-1), F(3))):
        limit = F(3, 2)/scale
        base = phi(center-2*scale, limit)
        actual = [phi(center+offset*scale, limit) for offset in (F(0), F(2))]
        diffs = [a-base for a in actual]
        assert all(0 <= d <= 6 for d in diffs)
        samples = [base+sum(d*2**k*all(bits[i*k:(i+1)*k])
                            for i, d in enumerate(diffs))/2
                   for bits in product((0, 1), repeat=2*k)]
        mean = sum(samples)/len(samples)
        assert mean == sum(actual)/2
        variance = sum((z-mean)**2 for z in samples)/len(samples)
        assert variance == (2**k-1)*sum(d*d for d in diffs)/4
        trials += len(samples)
    print(f"{trials} filter masks with exact means and variances")


def groups():
    # Universal safety of taking a row maximum of column minima per
    # block. Both groups have size at least one; ties count as high.
    checked = 0
    for flat in product((0, 1), repeat=9):
        for p, q in product(range(3), repeat=2):
            rows = [[p], [i for i in range(3) if i != p]]
            cols = [[q], [j for j in range(3) if j != q]]
            tab = [[max(min(flat[3*i+j] for j in y) for i in x)
                    for y in cols] for x in rows]
            for a, x in enumerate(rows):
                if any(all(flat[3*i+j] for j in range(3)) for i in x):
                    assert all(tab[a])
            for b, y in enumerate(cols):
                if any(not any(flat[3*i+j] for i in range(3)) for j in y):
                    assert not any(row[b] for row in tab)
            checked += 1
    print(f"{checked} grouped tables preserving both guarantees")


def perceptron():
    # A/8=1 and C^2=2, so the signed update is exactly row/2.
    mat = [(1, 1), (1, -1), (0, 1), (-1, 0)]
    n, scale = len(mat), 8
    count = longest = passed = 0
    for x in product(range(-4, 5), repeat=2):
        z = [F(0), F(0)]
        counts = [0]*(2*n)
        while True:
            errs = [dot(r, x)-dot(r, z) for r in mat]
            best = max(range(n), key=lambda i: abs(errs[i]))
            if abs(errs[best]) <= 1:
                break
            direction = 1 if errs[best] > 0 else -1
            before = sum((a-b)**2 for a, b in zip(x, z))
            counts[2*best + (direction < 0)] += 1
            z = [a+direction*F(b, 2) for a, b in zip(z, mat[best])]
            after = sum((a-b)**2 for a, b in zip(x, z))
            assert before-after >= F(scale**2, 64*2)
            assert sum(counts) <= 2*dot(x, x)
        assert z == [sum(F(counts[2*i]-counts[2*i+1], 2)*mat[i][j]
                         for i in range(n)) for j in range(2)]
        longest = max(longest, sum(counts))
        for off in range(4, 20):
            true = [dot(r, x)+off for r in mat]
            net = [dot(r, z)+off for r in mat]
            for a, b in zip(true, net):
                assert abs(a-b) <= F(scale, 8)
                assert (a > scale) <= (b > 7) <= (a > 6)
                assert (a > 2*scale) <= (b > 12) <= (a > scale)
                passed += 1
        count += 1
    print(f"{count} perceptron paths, at most {longest} updates, "
          f"{passed} deterministic threshold inclusions")


if __name__ == "__main__":
    deletion()
    bisection()
    lift()
    filtering()
    groups()
    perceptron()
