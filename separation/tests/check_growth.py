"""Finite checks of exponent arithmetic in the growing-chain matrix proof.

Python 3.11+, standard library. No floating-point simulation or huge n is
needed. These checks concern power counting, not probabilistic estimates.
Run without -O. check_chain.py separately tests matrix identities.
"""
from fractions import Fraction as Q
from math import comb
import json


def norms():
    # Powers of S, before converting p=S^(-K). A strict margin absorbs
    # absolute constants. Numerators involving n and rho are factored out.
    R, entropy, sparse, trace, gram = 10, 3, 25, 47, 30
    assert 2*R+entropy < sparse                     # (L3)
    assert max(2*R+sparse, 2*R+21) < trace
    assert (trace+entropy) < 2*gram                # (L4)
    assert max(Q(sparse, 2), Q(2*R+4, 2)) < 20     # light block
    assert Q(sparse, 2) < 13 < 15                  # cross and heavy blocks
    assert 2*R+1 < 22                              # B in Frobenius norm
    assert 21+Q(1, 2) < 30                         # E_0 times top squares
    assert max(gram, 2*15) < 31                    # D_heavy - C C^T
    assert 2*13 < 32 and max(31, 22, 21, 20) < 40
    # For K >= 10^6 each positive slack below increases with K.
    K = 10**6
    assert Q(K, 12) - (32+40) > Q(K, 20)
    assert Q(K, 20) > 0
    # Twenty-four terms cover all m >= 1, since the tail's exponent
    # surplus is linear in m. At order j, degree and bandwidth <= 4j+2.
    too_short = narrow = 0
    for m in range(1, 1025):
        loss = lambda terms: 32-Q(K*terms, 20)+K*m
        assert loss(24*m) < 0
        too_short += loss(20*m) >= 0
        degree = 2*(24*m)+2*(24*m-1)
        assert degree <= 96*m
        narrow += degree > 48*m
    assert too_short == narrow == 1024
    return dict(orders=1024, reject_short_series=too_short, reject_narrow_band=narrow)


def products():
    # For j new edge factors and q units of explicit degree, q-j of
    # the factors are diagonal. The G factors share the remaining degree.
    # A(z) = G(z)/(1 - (2z+2z^2)G(z)) with counting series G=1/(1-z).
    # Hence A(z)=1/(1-3z-2z^2). The j=0 term contributes one.
    sizes = [1, 3]
    wrong_count = cases = 0
    for r in range(1, 97):
        if r >= 2:
            sizes.append(3*sizes[-1]+2*sizes[-2])
        total = bad = 0
        for j in range(1, r+1):
            for q in range(j, min(2*j, r)+1):
                ways = comb(r-q+j, j)
                assert ways <= comb(r, j)
                total += (2**j)*comb(j, q-j)*ways
                bad += comb(j, q-j)*ways           # omit edge orientations
                cases += 1
        assert total+1 == sizes[r] <= 5**r
        wrong_count += bad+1 != sizes[r]
    assert wrong_count == 96
    # A factor of two covers splitting the order-two term. Since M=o(S),
    # eventually M <= S/1000. With log(5)<2, log(2)<1 and
    # log(Lambda)=S+o(1), the total factor is eventually below Lambda.
    assert 2*96+1 < 1000
    return dict(degrees=96, allocations=cases, reject_missing_orientations=wrong_count)


def induction():
    # Exponents of Lambda. Charge one power for counting all products,
    # one for S^10 in aggregate weights, and one for fixed constants.
    # A unit of explicit degree costs at most 56 in the absolute tail.
    # For the two martingales use variance <= Lambda^2/n per edge and
    # tail exponent Lambda^110. All comparisons are rational.
    checks = bad_degree = bad_middle = 0
    for r in range(1, 96*16+1):
        for g_ends in (0, 1, 2):
            gamma = 60*g_ends
            offset = 1000*(r-1)+gamma
            lin = offset+1
            # sqrt(variance * tail exponent) after summing L_ij^2.
            exponents = [lin+Q(2+1+110, 2)]
            if r >= 2:
                square = 1000*(r-2)+gamma+1
                # Centered-square deviation: variance and scale terms.
                exponents += [square+Q(4+1+110, 2), square+2+110]
            if r >= 3:
                # delta times a positive-degree entry, giving n^(-3/2).
                middle = 1000*(r-2)+gamma+1+2
                # For q>=3 the exponent decreases by 944 per unit, so
                # it suffices to check the two extreme degrees.
                high = lambda q: 1000*(r-q)+gamma+1+56*q
                assert high(r) <= high(3)
                assert max(high(3), middle) <= offset+100
                exponents.append(max(high(3), middle)+1)
                # Without the extra 1/sqrt(n) from G-I, summing J_ij
                # would give an n^0 term, too large for the n^-1/2 target.
                assert Q(-3, 2)+1 == Q(-1, 2)
                bad_middle += -1+1 > Q(-1, 2)
            assert max(exponents)+1 <= offset+300 < 1000*r+gamma
            # Incorrectly charging r instead of r-1 in the first-order term
            # would consume the induction's entire spare exponent.
            bad_degree += exponents[0]+1000 > 1000*r+gamma
            checks += 1
    assert bad_degree == checks and bad_middle == checks-6
    # Summing 96M degrees costs at most one more power of Lambda.
    assert 1000*96+120+1 < 100000
    return dict(endpoint_degrees=checks, reject_unspent_degree=bad_degree,
                reject_missing_middle_gain=bad_middle)


def distance():
    # Conjugation for bandwidth 96j, layer slope 1/2000 and cutoff M.
    # The worst loss on each interval occurs at the right endpoint.
    old_loss = 0
    for M in (1, 2, 3, 4, 16, 100, 1000, 10000):
        def worst(den):
            return max(min(den*M, 96*(j+1))-den*j for j in range(M))
        # Larger distances use exponent M on both sides.
        assert worst(2000) == 96 < 100
        old_loss += worst(1000) > 50
        assert 96*M < 2000*M < 10**6*M
    assert old_loss == 8
    return dict(chains=8, reject_loss_005_at_slope_001=old_loss)


def contraction():
    # Growing-chain (L6) and (L7). Express powers of p exactly. For
    # each strict inequality the positive margin improves as K increases.
    K = 10**6
    assert 35+30 == 65 and 2*35+22 < 110
    assert max(22+112, 21+2*65) < 160 < K/4
    assert Q(1, 4)-Q(".05") == Q(".20")
    assert Q(1, 2)-Q(".05") == Q(".45")
    assert Q(".45")+Q(1, 2) == Q(".95")
    assert Q(1, 2)-Q(".001") == Q(".499")
    assert max(100+22, 137+21) < 180 < K*(Q(".499")-Q(1, 4))
    assert 35+86 < 130
    assert Q(1, 2)-Q(130+5, K) > Q(".4")
    too_few = 0
    for M in range(1, 1025):
        # r_t/sqrt(n) <= S^30 p^(.4t)+4 p^(3M), L_t costs S^130.
        def slack(J):
            return min(Q(".4")*(J-1)-Q(160, K), 3*M-Q(130, K))-M
        assert slack(3*M+2) > 0
        too_few += slack(2*M+2) <= 0
    assert too_few > 0
    # Trial errors: clipping energy, remote and near-layer diagonal
    # terms, and the B bilinear term.
    assert max(36+2*100, 181+2*36, 25+2*101, 36+100+22) < 300
    return dict(lengths=1024, reject_short_recursion=too_few)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    print(json.dumps(dict(norms=norms(), products=products(), L5=induction(),
                          distance=distance(), contraction=contraction()),
                     sort_keys=True, indent=2))
