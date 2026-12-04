"""Exact, type-compressed checks of the repeated-violation construction.

The finite event here is a prefix of a legal grouped trial, with the
specified observable tie-breaking.  It imposes no lower bound on an
arbitrary protocol, or even on the final answer of that trial.
"""
from fractions import Fraction as F
from itertools import chain, combinations
from math import isqrt


def ceil(q):
    return -(-q.numerator // q.denominator)


def ceil_sqrt(z):
    t = isqrt(z)
    return t + (t * t < z)


def pay(row_depth, column_depth):
    return F(1) if row_depth >= column_depth else F(1, 2)


def powerset(items):
    return chain.from_iterable(combinations(items, r) for r in range(len(items) + 1))


def check_proxy(h, t, observed):
    """Pure minimax certificate for any observed column types on the event.

    At least one label of each earlier row depth is stored, and none of
    depth >= t. An observed column type denotes a queried label of that
    type. Unqueried labels of every type also occur in the completed table.
    """
    cols = range(1, h + 2)
    v, delta = F(1, 2), F(1, 256)
    known_depths = range(t)
    assert t in observed and max(observed) == t
    pure_feasible = [c for c in cols
                     if all(pay(d, c) <= v + delta for d in known_depths)]
    assert pure_feasible == list(range(t, h + 2))
    # A pure row that gives 1 against all columns of the completed table.
    # Unknown, unqueried entries are 1, and d=t is unknown before the scan.
    witness = min(d for d in range(t, h + 1)
                  if all(pay(d, j) == 1 for j in observed))
    assert witness == t
    for d in range(t):
        # Also excludes a proxy-identically-one unqueried row of older depth.
        assert pay(d, t) == F(1, 2)
    candidate = min(pure_feasible)
    assert candidate == t and pay(witness, candidate) == 1
    assert [d for d in range(h + 1) if pay(d, candidate) > v + 4 * delta] == list(range(t, h + 1))


def F_uniform(log_n, log_support):
    # Paper's L = ceil(log2(n))+1. Convexity and permutation symmetry on
    # the feasible face certify that this uniform point minimizes F.
    layers = log_n + 1 - log_support
    return layers - 1 + F(1, 2**layers)


def check_sizes(k, base_bits=512):
    """n=2^(base_bits*k*(k-1)), each nested size ratio rho=n^(-1/(k-1))."""
    a, h = F(1, k), k - 2
    log_n = base_bits * k * (k - 1)
    n = 2**log_n
    shrink_bits = base_bits*k
    rho = F(1, 2**shrink_bits)
    H, C = k + 1, 8*k
    T = ceil_sqrt(16*H*C)
    delta = F(1, 128*(H+1))
    D = 2**(8 + ceil(a*(log_n+1)))
    inv_eta = T*2**(log_n//k)
    inv_xi = 1000*T*H
    # Explicit sufficient row/column draw counts, using ln(x)<=log2(x)
    # and loose upper bounds on the logs for readability.
    test_rows = ceil(2*delta**(-2)*(log_n+2))
    m_row = ceil(inv_eta*(test_rows*log_n + inv_xi.bit_length()))
    gamma = delta / 8
    test_cols = ceil(2*gamma**(-2)*(log_n+2))
    m_col = ceil(4*D/delta*(test_cols*(log_n+2) + log_n+1+inv_xi.bit_length()))
    assert n*rho**h >= m_row
    assert m_col >= log_n and rho <= F(1, 2)
    # Miss the whole current type with prob <= (3/4)^m_col; represent a
    # deliberately looser bound requiring only log_n rational factors.
    fail_bound = h*((m_row+m_col)*rho + F(3,4)**log_n)
    assert fail_bound < F(1, 2**200)
    excess = F(0)
    for t in range(1, h + 1):
        prefix_support = n*rho**(t-1)
        next_support = prefix_support*rho
        assert prefix_support.denominator == next_support.denominator == 1
        cap_ratio = D*(next_support/prefix_support + next_support/n)/2
        tail = 1-cap_ratio
        assert tail > F(99,100)
        oldF = F_uniform(log_n, log_n-(t-1)*shrink_bits)
        newF = F_uniform(log_n, log_n-t*shrink_bits)
        assert tail*(D.bit_length()-1-4) <= 2*(newF-oldF)
        excess += F(1, 2)
    return h, excess, log_n, fail_bound < F(1, 2**200)


if __name__ == "__main__":
    count = 0
    for h in range(1, 9):
        for t in range(1, h + 1):
            for earlier in powerset(list(range(1, t))):
                check_proxy(h, t, (*earlier, t))
                count += 1
    print("Proxy certificates for distinct observed-type sets:", count)
    for k in (4, 5, 6, 8, 12, 16):
        h, e, log_n, tiny = check_sizes(k)
        print(f"k={k}, log2(n)={log_n}, repeated marks={h}, "
              f"sum positive excess={e}, prefix failure < 2^-200: {tiny}")
