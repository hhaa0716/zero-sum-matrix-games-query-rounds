"""Exact rational checks of the local algebra in the chain posterior argument.

Python 3.10+, no dependencies. This checks the conditional score, the
correction recursion, and the polynomial identities before the two
integrations by parts in (L7). It does not check tail bounds, limits,
or the validity of the analytic contour shift.
"""
from fractions import Fraction as Q
from math import comb
import json


# A path U0, V1, W, terminal. Damping acts on coordinate 3 only.
I = range(4)
edges = [(0, 1, Q(1, 16), Q(2, 9)), (1, 2, Q(1, 16), Q(-1, 7)),
         (2, 3, Q(1, 64), Q(1, 5))]
D = [[Q(0) for j in I] for i in I]
A = [[Q(0) for j in I] for i in I]
for i, j, d, x in edges:
    D[i][j] = D[j][i] = d
    A[i][j] = A[j][i] = x
h = [Q(-1, 3), Q(0), Q(1, 11), Q(0)]
precision = [Q(1, 2), Q(0), Q(1, 40), Q(0)]
g = Q(-4, 7)
H = [[(1 + sum(D[i]) + precision[i]) * (i == j) - A[i][j]
      for j in I] for i in I]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def act(B, x):
    return [dot(row, x) for row in B]


def inverse(B):
    rows = [row[:] + [Q(i == j) for j in I] for i, row in enumerate(B)]
    for k in I:
        assert rows[k][k] > 0
        rows[k] = [v / rows[k][k] for v in rows[k]]
        for i in I:
            if i != k:
                rows[i] = [a-rows[i][k]*b for a, b in zip(rows[i], rows[k], strict=True)]
    J = [row[4:] for row in rows]
    assert all(act(B, J[i]) == [Q(i == j) for j in I] for i in I)
    return J


def partial(f, u, i, s):
    # Centered interpolation is exact for degree <= 2s in x_i.
    value = Q(0)
    for t in range(1, s+1):
        left, right = u[:], u[:]
        left[i] -= t
        right[i] += t
        weight = Q((-1)**(t+1)*comb(2*s, s-t), t*comb(2*s, s))
        value += weight*(f(right)-f(left))
    return value


def check(beta, k, a, counts):
    u = [Q(4, 9), Q(-2, 5), Q(1, 3), Q(11, 13)]

    def log_density(x):
        return (dot(x, h) - sum((1+precision[i])*x[i]**2 for i in I)/2
                + sum(z*x[i]*x[j] - d*x[i]**2*x[j]**2/2 for i, j, d, z in edges)
                - (x[3]/2)**(2*k) + beta*g*x[2] - beta**2*x[2]**2/2)

    score = [partial(log_density, u, j, max(k, 2)) for j in I]
    f = act(D, [x*x-1 for x in u])
    delta = [Q(0)]*4
    for iteration in range(3):
        K = [[H[i][j]+delta[i]*(i == j) for j in I] for i in I]
        J = inverse(K)
        m = act(J, h)
        ahead = act(D, [J[j][j]-1+m[j]**2 for j in I])
        r = [-u[j]*(f[j]-delta[j]) for j in I]
        r[2] += beta*g-beta**2*u[2]
        r[3] -= k*(u[3]/2)**(2*k-1)
        main = act(K, [u[j]-m[j] for j in I])
        assert score == [r[j]-main[j] for j in I]
        counts['scores'] += 1
        counts['omit_delta'] += any(delta[j]*u[j] for j in I)

        # For the endpoints, scale 2 corresponds to n=16, p=3/16,
        # N_i=1, hence lambda_i=1/4. Interior forms use unit scale.
        for i in I:
            scale = 2 if i in (0, 3) else 1
            w = [scale*x for x in D[i]]
            trace = sum(w[j]*J[j][j] for j in I)
            mean = sum(w[j]*m[j]**2 for j in I)

            def Y(x):
                return sum(w[j]*x[j]**2 for j in I)-trace-mean

            def base(x):
                return act(J, [w[j]*(x[j]+m[j]) for j in I])

            y = Y(u)
            assert y == scale*(f[i]-ahead[i])
            div = sum(partial(lambda x: base(x)[j]*Y(x)**(a-1), u, j, a)
                      for j in I)
            lhs = div+dot(score, base(u))*y**(a-1)
            corr = dot([w[j]*u[j] for j in I], base(u))*y**(a-2)
            rhs = -y**a+dot(r, base(u))*y**(a-1)+2*(a-1)*corr
            assert lhs == rhs
            counts['quadratic'] += 1
            counts['omit_mean_square'] += y+mean != scale*(f[i]-ahead[i])
            counts['halve_gradient'] += lhs != rhs-(a-1)*corr

        q = [Q(0), Q(0), Q(3, 5), Q(-4, 5)]
        w = act(J, q)
        def linear(x):
            return dot(q, x)-dot(q, m)
        y = linear(u)
        div = sum(partial(lambda x: w[j]*linear(x)**(a-1), u, j, a) for j in I)
        lhs = div+dot(score, w)*y**(a-1)
        rhs = -y**a+dot(r, w)*y**(a-1)+(a-1)*dot(q, w)*y**(a-2)
        assert lhs == rhs
        counts['linear'] += 1
        counts['omit_residual'] += lhs != rhs-dot(r, w)*y**(a-1)
        delta = ahead


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable checks')
    counts = dict(scores=0, quadratic=0, linear=0, omit_delta=0,
                  omit_mean_square=0, halve_gradient=0, omit_residual=0)
    for beta, k, a in [(Q(0), 2, 2), (Q(2, 11), 3, 4), (Q(-1, 8), 4, 6)]:
        check(beta, k, a, counts)
    assert min(counts.values()) > 0
    print(json.dumps(counts, sort_keys=True))
