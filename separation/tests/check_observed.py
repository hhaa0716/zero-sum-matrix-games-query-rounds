"""Small exact checks for the observed-action appendix. Python >= 3.10.

This exhausts finite examples of the posterior and admission arguments.
It does not prove a theorem about all protocols, dimensions or horizons.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
import json


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def bern(y, p):
    return p if y else (1 - p)


def address(h):
    """Visits through the original, a complement, a second row, then adapts."""
    if not h:
        return (0, 0)
    if len(h) == 1:
        return (0, 1)
    if len(h) == 2:
        return (2, 0)
    return (2 * (h[-1] ^ h[0]) + h[-2], h[-1] ^ h[1])


def posterior_test(nu, horizon=6):
    # Two rows, two columns of independent bits conditional on two marks.
    # The numbers are for a local test, not a proposed finite hard game.
    z = (F(1, 2), F(3, 4))
    pi, s, D, u = F(1, 5), nu / 32, 3, F(1, 8)
    C = 1 + 200 * s**2
    worlds = {}
    for m in product((0, 1), repeat=2):
        for b in product((0, 1), repeat=4):
            worlds[m, b] = (prod(bern(t, pi) for t in m)
                            * prod(bern(v, z[m[c // 2]]) for c, v in enumerate(b)))
    require(sum(worlds.values()) == 1, "prior")
    cells = range(4)

    def reply(v, flip, y):
        return bern(y, (1 - nu * (v ^ flip)) / 2)

    def potential(r, count):
        return 2 * r + (u * C**(D - count) / r if count <= D else 0)

    def walk(h, lik, weights, counts):
        total = sum(weights.values())
        ratios = [b / a for a, b in lik]
        scale = [[(1 - t) * a + t * b for t in z] for a, b in lik]
        f = [[t * lik[c][1] / scale[c][k] for k, t in enumerate(z)] for c in cells]
        mark = []
        for row in (0, 1):
            w = [bern(k, pi) * prod(scale[2 * row + l][k] for l in (0, 1))
                 for k in (0, 1)]
            mark.append(w[1] / sum(w))
        for (m, b), wt in weights.items():
            factored = (prod(bern(v, mark[r]) for r, v in enumerate(m))
                        * prod(bern(v, f[c][m[c // 2]]) for c, v in enumerate(b)))
            require(wt / total == factored, "transcript posterior factorization")
        info = 0
        for c in cells:
            if not F(1, 2) <= ratios[c] <= 2:
                info += 1
                require(min(abs(t - v) for t, v in zip(z, f[c])) >= F(1, 16),
                        "informative cell displacement")
            else:
                require(f[c][1] - f[c][0] >= F(3, 5) * (z[1] - z[0]),
                        "uninformative cell separation")
            require((nu / 2) * (f[c][1] - f[c][0]) <= 6 * s,
                    "bounded predictive difference")
        if len(h) == horizon:
            energy = sum(wt * sum((f[c][m[c // 2]] - z[m[c // 2]])**2
                                  for c in cells) for (m, b), wt in weights.items())
            return total, mark, info * total, energy, 1
        c, flip = address(h)
        i = c // 2
        next_counts = counts.copy()
        next_counts[i] += 1
        kids = []
        for y in (0, 1):
            updated = [(a, b) for a, b in lik]
            updated[c] = tuple(lik[c][v] * reply(v, flip, y) for v in (0, 1))
            ws = {(m, b): w * reply(b[c], flip, y) for (m, b), w in weights.items()}
            kids.append(walk(h + (y,), updated, ws, next_counts))
        require(sum(k[0] for k in kids) == total, "transcript split")
        for row in (0, 1):
            require(sum(k[0] * k[1][row] for k in kids) == total * mark[row],
                    "posterior martingale")
            require(sum(k[0] * potential(k[1][row], next_counts[row]) for k in kids)
                    <= total * potential(mark[row], counts[row]), "row supermartingale")
            if i != row:
                require(all(k[1][row] == mark[row] for k in kids), "untouched row")
            else:
                require(sum(k[0] / k[1][i] for k in kids) <= total * C / mark[i],
                        "inverse probability bound")
        return (total, mark, sum(k[2] for k in kids), sum(k[3] for k in kids),
                1 + sum(k[4] for k in kids))

    mass, _, info, energy, nodes = walk((), [(F(1), F(1))] * 4, worlds, [0, 0])
    require(mass == 1 and info > 0, "nontrivial tree")
    require(info <= 256 * energy and energy <= horizon * nu**2, "energy charge")
    return dict(noise_scale=str(nu), nodes=nodes, hidden_worlds=len(worlds),
                leaves=2**horizon, informative_mass=str(info), energy=str(energy))


def admission_test(horizon=16):
    # Gains and estimates range over a quarter-unit grid. Track every possible
    # unproposed path satisfying the post-crossing suffix-error bound.
    states = {(0, 0, None)}
    peak = attempts = 0
    for _ in range(horizon):
        nxt = set()
        for (total, reflected, drift), g, estimate in product(states, range(-4, 5),
                                                             range(-4, 5)):
            attempts += 1
            peak = max(peak, total)
            value = total + g
            if drift is None:
                error = 0 if value > 4 else None
            else:
                error = drift + estimate - g
                if abs(error) > 3:
                    continue
            r = max(0, reflected + estimate)
            if r <= 4:
                require(value <= 16, "unproposed gain bound")
                nxt.add((value, r, error))
            else:
                require(F(value, 4) + F(1, 8) <= 6, "post-admission gain bound")
        states = nxt
    return dict(stages=horizon, transitions=attempts, max_unproposed=str(F(peak, 4)))


if __name__ == "__main__":
    print(json.dumps(dict(posterior=[posterior_test(x) for x in (F(1, 2), F(3, 8))],
                          admission=admission_test(), result="PASS"), sort_keys=True))

