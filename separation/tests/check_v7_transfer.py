"""Finite, exact checks for confidence amplification and the testing kernel.

Python 3.11+, standard library. No inputs or random choices. The checks
exercise discrete instances, not asymptotic bounds or formal proofs.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, factorial
import json


def require(ok):
    if not ok:
        raise AssertionError("A finite implication failed")


def changed_row():
    # s=1/4, p=1/32, d=2. Use units of 1/16 for the column mixture.
    # A base row for each pair of columns can be realized by padding with
    # zeros to n>=56. The eight active coordinates carry the entire mass.
    # By permutation symmetry we can fix the k queried positions.
    s = F(1, 4)
    p = (1 - 2*s) / 16
    require(p == F(1, 32))
    cases = 0
    for y in product(range(4), repeat=8):
        if sum(y) != 16 or sum(sorted(y)[-2:]) > 5:
            continue
        for k in range(3):
            require(F(sum(y[:k]), 16) <= s+2*p)
            same = good = 0
            for new in product((0, 1), repeat=8-k):
                # Previously read bits must remain 0. This is unnormalized
                # probability mass in units of 32^(-8).
                mass = 31 ** sum(new)
                same += mass
                zero = sum(w for w, bit in zip(y[k:], new) if not bit)
                if zero <= 1:
                    reward = F(16 - sum(y[:k]) - zero, 16)
                    require(reward >= 1-4*p-s and reward-3*p > s)
                    good += mass
            require(F(same, 32**8) == p**k and 2*good >= same)
            cases += 1
    for a in range(1, 128):
        s = F(a, 256)
        p = (1-2*s)/16
        require(1-7*p-s > s)
        require(1-7*p-2*s == 9*p)
    require(cases > 0)
    return cases


def groups():
    # Algebra after Hoeffding. Test several rational stand-ins b >= 1
    # for log n. The first stage keeps ceil(n/b) labels per side.
    cases = 0
    for n in range(2, 61):
        for b in (F(1), F(3, 2), F(2), F(7, 3), F(5), F(10)):
            if b > n:
                continue
            k = ceil(n/b)
            for delta in (F(1, 3), F(1, 7), F(1, 256), F(1, n*n)):
                rho = min(delta, 1 / b)
                best = rho / (8*b)
                crowded = n*best/k
                second = k*rho/(8*n)
                require(crowded <= rho/8 and second <= rho/8)
                require(2*(best+crowded+second) <= rho <= delta)
                require(b*(rho + b**-4) <= 2)
                cases += 1
    return cases


def verifier():
    # h=2 grid units and s=16 units. Three actions, two survivors.
    # Enumerate all orderings, including ties, via permutation symmetry.
    cases = discarded = unshifted_fails = 0
    for a in product(range(5), repeat=3):
        best = a.index(max(a))
        for err in product(range(-3, 4), repeat=3):
            if abs(err[best]) > 1 or sum(abs(e)>1 for e in err) >= 2:
                continue
            top = sorted(range(3), key=lambda j: -(a[j]+err[j]))[:2]
            require(max(a[j] for j in top) >= max(a)-2)
            discarded += int(best not in top)
            for u, v in product(range(-1, 2), repeat=2):
                m = max(a[top[0]]+u, a[top[1]]+v)
                require(abs(m+1-max(a)) <= 2)
                unshifted_fails += int(abs(m-max(a)) > 2)
                cases += 1
    require(discarded > 0 and unshifted_fails > 0)
    # Translate the true lower endpoint to 0, test both possible
    # extremal values of the game and both signs of the errors.
    for gap, e, f in product(range(33), range(-2, 3), range(-2, 3)):
        lo, hi = e, gap + f
        if gap <= 4:
            require(hi-lo <= 8)
        if hi-lo <= 8:
            require(gap <= 12)
            for value in (0, gap):
                require(abs(lo+hi-2*value) <= 12)
    return dict(cases=cases, discarded_best_first_lists=discarded,
                negative_control_unshifted_failures=unshifted_fails)


def kernel():
    # omega is a sum of m independent uniforms on [-1,1]. Compute its
    # moments by binomial convolution and the Taylor coefficients of
    # sinc(t)^m separately. Then compare exact sign averaging of the
    # integrated finite product with evaluation at the conditional means.
    degree = 10
    moment = [F(1)] + [F(0)]*degree
    coeff = moment[:]
    cases = 0
    for m in range(1, 9):
        moment = [sum(comb(k,j)*moment[k-j]/(j+1)
                      for j in range(0,k+1,2)) for k in range(degree+1)]
        coeff = [sum((-1)**(j//2)*coeff[k-j]/factorial(j+1)
                     for j in range(0,k+1,2)) for k in range(degree+1)]
        for k in range(degree+1):
            require(coeff[k] == (-1)**(k//2)*moment[k]/factorial(k))
        if m % 2:
            continue

        def integrate(xs):
            # Real integral of prod_j (1 + i omega xs[j]).
            poly = [F(1)]
            for x in xs:
                poly.append(F(0))
                for j in range(len(poly)-1, 0, -1):
                    poly[j] += x*poly[j-1]
            return sum((-1)**(j//2)*poly[j]*moment[j]
                       for j in range(0,len(poly),2))

        for n in (2, 4, 6):
            for t in (0, -8, -17, 9):
                s = F(1, 32)
                for marks in ([1]*n, [1]*(n-1) + [F(-1, 5)]):
                    means = [s*t*a for a in marks]
                    total = prob = F(0)
                    for signs in product((-1, 1), repeat=n):
                        mass = F(1)
                        for z, mu in zip(signs, means):
                            mass *= (1+z*mu)/2
                        prob += mass
                        total += mass*integrate([z/(s*n) for z in signs])
                    require(prob == 1 and total == integrate([u/(s*n) for u in means]))
                    if t == 0:
                        require(total == 1)
                    cases += 1
    return cases


if __name__ == "__main__":
    print(json.dumps(dict(changed_row=changed_row(), groups=groups(),
                          verifier=verifier(), kernel=kernel(), status="PASS"),
                     sort_keys=True))
