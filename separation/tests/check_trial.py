"""Finite tests of adaptive matrix and posterior identities. Python 3.11, stdlib.

Exact rational enumeration checks both trial vectors, block residuals,
conditional covariance, drift cancellation, score and divergence identities. The last test
integrates a damped two-variable posterior numerically. These are small
algebra checks, not proofs of the concentration or asymptotic bounds.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, fsum, sqrt
import json


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def plus(x, y, c=1):
    return tuple(a+c*b for a, b in zip(x, y, strict=True))


def mul(x, y):
    return tuple(a*b for a, b in zip(x, y, strict=True))


def mv(A, x):
    return tuple(dot(row, x) for row in A)


def tr(A):
    return tuple(zip(*A, strict=True))


def blocks():
    cases = residuals = missing_cross = missing_field = 0
    sharp = missing_precision = 0
    e = (Q(1, 3), Q(1, 37), Q(1, 41))
    for mask in product((0, 1), repeat=6):
        d = tuple(tuple(mask[3*i+j]*Q(1+(i+j) % 2, 12)
                        for j in range(3)) for i in range(2))
        dl, dr = tuple(map(sum, d)), tuple(map(sum, tr(d)))
        for sign in (-1, 1):
            A = tuple(tuple(mask[3*i+j]*Q((-1)**(i+j)*(2+i+sign*j), 16)
                            for j in range(3)) for i in range(2))
            At = tr(A)
            # Form H explicitly, independently of the residual formula.
            H = tuple(tuple((int(i == j)*(1+q) if (i < 2) == (j < 2)
                            else -A[min(i, j)][max(i, j)-2])
                            for j in range(5))
                      for i, q in enumerate(dl+plus(dr, e)))
            for x in ((1, 0), (0, 1), (Q(-2, 3), Q(3, 4))):
                y = mv(At, x)
                lhs = plus(mv(H, x+y), x+(0, 0, 0), -1)
                rhs = plus(mul(dl, x), mv(A, y), -1)+mul(plus(dr, e), y)
                assert lhs == rhs
                residuals += 1
            for g, P in product(((0, 1, -2), (0, -3, 1)),
                                product((0, 1), repeat=2)):
                a = mv(A, g)
                b = mv(At, mul(P, a))
                vy = plus(g, b)
                lhs = 2*dot(g, vy)-dot(a+vy, mv(H, a+vy))-dot(g, g)
                mixed = 2*dot(mv(At, plus(a, mul(P, a), -1)), b)
                field = dot(vy, mul(e, vy))
                rhs = (dot(a, a)-dot(g, mul(dr, g))
                       +dot(b, b)-dot(a, mul(dl, a))+mixed
                       -2*dot(g, mul(dr, b))-dot(b, mul(dr, b))-field)
                assert lhs == rhs
                missing_cross += lhs != rhs-mixed
                missing_field += lhs != rhs+field
                cases += 1
                if P == (1, 1):
                    # b = (A^T A - D_R)g absorbs both mixed terms.
                    b = plus(mv(At, a), mul(dr, g), -1)
                    vy = plus(g, b)
                    lhs = 2*dot(g, vy)-dot(a+vy, mv(H, a+vy))-dot(g, g)
                    rhs = (dot(a, a)-dot(g, mul(dr, g))
                           +dot(b, b)-dot(a, mul(dl, a))
                           -dot(b, mul(dr, b))-dot(vy, mul(e, vy)))
                    assert lhs == rhs
                    missing_precision += lhs != rhs+dot(b, mul(dr, b))
                    sharp += 1
    assert min(missing_cross, missing_field, missing_precision) > 0
    return dict(trial=cases, residual=residuals,
                sharpened=sharp, reject_missing_precision=missing_precision,
                reject_missing_cross=missing_cross, reject_missing_field=missing_field)


def adaptive_tree():
    # Fresh noise with the first four moments of a standard normal.
    law = tuple(zip(range(-2, 3), (1, 2, 6, 2, 1)))
    assert [sum(Q(w, 12)*z**k for z, w in law) for k in range(5)] == [1, 0, 1, 0, 3]
    u = (Q(3, 5), Q(-4, 5))
    v = (Q(4, 5), Q(3, 5))
    b = ((Q(-1, 3), Q(1, 5)), (Q(1, 4), Q(1, 6)))
    g = (Q(-2, 3), Q(5, 4))
    nodes = leaves = increments = rejects = 0
    total_mass = second = bracket = 0

    def off(Z, vec=u):
        # offdiag(Z^T Z)vec in dimension two
        t = sum(row[0]*row[1] for row in Z)
        return t*vec[1], t*vec[0]

    def energies(Z, unused):
        c, a = off(Z, g), mv(Z, g)
        dl = tuple(sum(b[i][j]**2 for j in range(2) if (i, j) not in unused)
                   for i in range(2))
        return dot(c, c), dot(a, mul(dl, a))

    drift_total = gap_total = reject_exact_cancel = reject_old_diagonal = 0

    def visit(Z, unused, seed, mass, variance, trace, maxima, direction, drift):
        nonlocal nodes, leaves, increments, rejects, total_mass, second, bracket
        nonlocal drift_total, gap_total, reject_exact_cancel, reject_old_diagonal
        r = max(abs(t) for row in b for t in row)
        counts = [sum((i, j) not in unused for j in range(2)) for i in range(2)]
        if not unused or (len(unused) <= 2 and seed % 4 == 0):
            assert trace <= 2*r*r*(dot(counts, maxima)+sum(dot(z, z) for z in Z))
            assert variance <= 2*r*r*(sum(maxima)+sum(direction))
            total_mass += mass
            second += mass*dot(v, off(Z))**2
            bracket += mass*variance
            c2, aDa = energies(Z, unused)
            gap_total += mass*(c2-aDa)
            drift_total += mass*drift
            leaves += 1
            return
        nodes += 1
        i, j = unused[seed % len(unused)]
        remaining = tuple(p for p in unused if p != (i, j))
        e = (int(j == 0), int(j == 1))
        coeff = plus(tuple(dot(Z[i], u)*a for a in e), Z[i], u[j])
        dc = b[i][j]**2
        target = tuple(dc*x*y for x in coeff for y in coeff)
        z_bar = (0, 0)
        observed = (0,)*4
        centered = 0
        scale = b[i][j]*g[j]
        cross = dot(Z[i], g)
        c2, aDa = energies(Z, unused)
        dc2 = daDa = 0
        dl = sum(b[i][k]**2 for k in range(2) if (i, k) not in unused)
        row2 = dot(Z[i], Z[i])
        # Compare the two predictable drifts at the pre-read row. Both
        # contain dc*cross^2. The second energy uses the NEW diagonal.
        gap = dc*g[j]**2*(row2-dl-dc)
        for noise, w in law:
            nxt = [list(row) for row in Z]
            nxt[i][j] = b[i][j]*noise
            delta = plus(off(nxt), off(Z), -1)
            assert delta == tuple(t*nxt[i][j] for t in coeff)
            # Using the post-read row in the update would double count the diagonal.
            wrong = plus(tuple(dot(nxt[i], u)*a for a in e), nxt[i], u[j])
            rejects += delta != tuple(t*nxt[i][j] for t in wrong)
            z_bar = plus(z_bar, delta, Q(w, 12))
            observed = plus(observed, tuple(x*y for x in delta for y in delta), Q(w, 12))
            centered += Q(w, 12)*(dot(nxt[i], g)**2-cross**2-scale**2)**2
            new_c2, new_aDa = energies(nxt, remaining)
            dc2 += Q(w, 12)*(new_c2-c2)
            daDa += Q(w, 12)*(new_aDa-aDa)
            increments += 1
            visit(nxt, remaining, seed*3+noise+2, mass*Q(w, 12),
                  variance+dc*dot(coeff, v)**2, trace+dc*dot(coeff, coeff),
                  tuple(max(y, dot(z, u)**2) for y, z in zip(maxima, nxt)),
                  tuple(max(y, dot(z, v)**2) for y, z in zip(direction, nxt)), drift+gap)
        assert z_bar == (0, 0) and observed == target
        assert centered == 4*cross**2*scale**2+2*scale**4
        assert dc2 == dc*(cross**2+g[j]**2*row2)
        assert daDa == dc*(cross**2+g[j]**2*(dl+dc))
        assert dc2-daDa == gap
        reject_exact_cancel += dc2 != daDa
        reject_old_diagonal += dc2-daDa != dc*g[j]**2*(row2-dl)

    visit(((0, 0), (0, 0)), tuple(product(range(2), repeat=2)), 1, Q(1), 0, 0, (0, 0), (0, 0), 0)
    assert total_mass == 1 and second == bracket > 0 and rejects > 0
    assert gap_total == drift_total != 0 and min(reject_exact_cancel, reject_old_diagonal) > 0
    return dict(nodes=nodes, leaves=leaves, increments=increments, reject_post_read=rejects,
                drift_checks=nodes, reject_exact_cancel=reject_exact_cancel,
                reject_old_diagonal=reject_old_diagonal)


def posterior():
    """Check the weighted divergence identity and its linear analogue.

    One left and one right coordinate suffice to retain interaction, target
    and damping. At fixed x the conditional distribution of y is Gaussian.
    """
    points = checks = reject_trace = reject_factor = reject_shift = 0
    for d, A, h, alpha in product((Q(1, 8), Q(1, 3)), (Q(-1, 4), Q(1, 2)),
                                  (Q(-1, 2), Q(1, 3)), (0, Q(1, 4))):
        e0, g, R = Q(2, 7), Q(-5, 4), Q(3, 2)
        omega = d*g**2
        # H = ((l,-A),(-A,r)), first column of H^{-1} is (a,b).
        l, r = 1+d, 1+d+e0
        determinant = l*r-A*A
        a, b = r/determinant, A/determinant
        for x, y, m in product((Q(-3, 2), Q(-1, 3), Q(1, 2)), (Q(-1, 2), 0, 1), (2, 4, 6)):
            F = omega*(x*x-1)
            rx = -d*x*(y*y-1)-4*x**3/R**4
            ry = -d*y*(x*x-1)+alpha*g-alpha**2*y
            sx = -x+A*y-d*x*y*y-4*x**3/R**4
            sy = -(1+e0)*y+A*x+h-d*y*x*x+alpha*g-alpha**2*y
            assert (sx, sy) == (-l*x+A*y+rx, -r*y+A*x+h+ry)
            # The first component of H^{-1}(0,h) is b*h. Use the
            # plus sign in the vector field, opposite to the score.
            mu = b*h
            J = omega*(a-1)+omega*mu**2+omega*(x+mu)*(a*rx+b*ry)
            q = omega**2*x*(x+mu)*a
            div = omega*a*F**(m-1)+2*(m-1)*omega**2*a*x*(x+mu)*F**(m-2)
            weighted = div+omega*(x+mu)*F**(m-1)*(a*sx+b*sy)
            rhs = F**(m-1)*J+2*(m-1)*F**(m-2)*q-F**m
            assert weighted == rhs
            # Constant-direction field for G = <Omega H^{-1}(0,h),u>.
            c = omega*b*h
            G = c*x
            lin = (m-1)*a*c*c*G**(m-2)+c*G**(m-1)*(a*sx+b*sy)
            assert lin == (m-1)*a*c*c*G**(m-2)+G**(m-1)*(c*(a*rx+b*(h+ry))-G)
            reject_trace += weighted != rhs-omega*(a-1)*F**(m-1)
            reject_factor += weighted != rhs-(m-1)*F**(m-2)*q
            reject_shift += weighted != rhs-omega*mu**2*F**(m-1)
            points += 1
        # Independent integral test. Integrate y exactly then integrate x
        # on [-7,7] by midpoint quadrature, with a conservative tolerance.
        D, B, H, T, E, G, O, A1, B1, RR = map(float, (d, A, h, alpha, e0, g, omega, a, b, R))
        terms = []
        for j in range(700):
            x = -7+(j+.5)/50
            prec = 1+E+T*T+D*x*x
            mean = (H+T*G+B*x)/prec
            weight = exp(-x*x/2-(x/RR)**4+.5*mean**2*prec)/sqrt(prec)
            rx = -D*x*(mean**2+1/prec-1)-4*x**3/RR**4
            ry = -D*mean*(x*x-1)+T*G-T**2*mean
            mu = B1*H
            terms.append((weight, O*(x*x-1), O*(A1-1+mu**2)+O*(x+mu)*(A1*rx+B1*ry),
                          O*O*x*(x+mu)*A1))
        for m in (2, 4, 6):
            lhs = fsum(w*f**m for w, f, _, _ in terms)
            rhs = fsum(w*(f**(m-1)*t+2*(m-1)*f**(m-2)*q) for w, f, t, q in terms)
            assert abs(lhs-rhs) <= 2e-11*max(1, abs(lhs))
            checks += 1
    assert min(reject_trace, reject_factor, reject_shift) > 0
    return dict(pointwise=points, integrated=checks,
                reject_missing_trace=reject_trace, reject_wrong_factor=reject_factor,
                reject_missing_shift=reject_shift)


if __name__ == "__main__":
    print(json.dumps(dict(blocks=blocks(), adaptive=adaptive_tree(), posterior=posterior()),
                     sort_keys=True, indent=2))
