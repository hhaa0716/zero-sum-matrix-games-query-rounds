"""Exact exponent and constant checks for the superposed Gaussian chain.

Run with Python 3 and no packages. This tests algebraic implications of
the stated estimates, not adaptive concentration or analytic identities.
All comparisons are exact. No evaluation of N = exp(exp(S)) is needed.
"""
from collections import Counter
from fractions import Fraction as F
from math import factorial
import json


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def check():
    counts = Counter()
    margins = {}
    rejected = []

    def exact(group, label, lhs, rhs):
        require(lhs == rhs, (group, label, lhs, rhs))
        counts[group] += 1

    def smaller(group, label, lhs, rhs, report=False):
        require(lhs < rhs, (group, label, lhs, rhs))
        counts[group] += 1
        if report:
            margins[label] = str(rhs - lhs)

    def reject(label, proposed):
        require(not proposed, ("negative control unexpectedly passed", label))
        rejected.append(label)

    # Write T=S/log S, Y=1+Ns^2, A=exp(10^10). Then
    # X=A*Y, U=A*T^(1/2)*Y^(1/6), R=U^3 and p=U^(-48).
    # Y in [1,2*S^7]. Use exponent pairs in T and Y for identities.
    P = 48
    D = F(2)                      # O(U^2) layers
    A_log = 10**10
    ut, uy = F(1, 2), F(1, 6)
    yt = F(7)
    uhi = ut+yt*uy
    exact("scales", "U upper power", uhi, F(5, 3))
    exact("scales", "layers vs U^2", D*ut, 1)
    exact("scales", "budget power in T", P*ut, 24)
    exact("scales", "budget power in Y", P*uy, 8)
    exact("scales", "largest denominator power in S", P*uhi, 80)
    smaller("scales", "p floor for top latent powers", P*uhi, 120)
    exact("scales", "relative cutoff power in T", 3*ut, F(3, 2))
    exact("scales", "relative cutoff power in Y", 3*uy-F(1, 2), 0)
    exact("scales", "largest radius polynomial power", yt+6*uhi, 17)
    # For sufficiently large S, log U >= (log S)/4, hence
    # M<=T/3+1 and m=10^6 M+1<=10^6 T for T>=3.
    smaller("scales", "M lower log coefficient", F(1, 4), ut)
    smaller("scales", "M upper envelope", 10**6*(F(3, 3)+1)+1, 3*10**6)
    # e>2, so e^(2*10^10)>2^40 and e^((5/2)*10^10)>2^40.
    smaller("scales", "dimension constant", 2*10**6, 2**40)
    smaller("scales", "lifted coefficients", 8*2*10**9, 2**40)
    smaller("scales", "constant comparison exponent", 40, 2*A_log)
    # p^M is between exp(-4S)*p and exp(-4S).
    # The exponents below refer to exp(S), excluding fixed powers of S.
    smaller("scales", "Cauchy exponent", 2, 4)
    smaller("scales", "real chi-square transfer", 2, 3)
    smaller("scales", "crude non-damping moment", 3, 15)
    smaller("scales", "moment-Markov exponent", 19, 20)
    smaller("scales", "damping absorbs trial cutoff", 2, F(5, 2))
    smaller("scales", "damping absorbs cutoff tail", F(5, 2), 6*ut)
    smaller("scales", "reverse test T exponent", 4, P*ut)
    smaller("scales", "reverse test Y exponent", 2, P*uy)
    # log 2 > 1/2, so n*2^(1-L) vanishes.
    smaller("scales", "hybrid Taylor sum", 1, F(40, 2))
    # Priors. exp(11/4)>13 by its positive Taylor polynomial.
    # The stricter 8*(1+11/4)=30 needs a little room for outer nodes.
    smaller("priors", "near log upper bound", 13, sum(F(27, 10)**i/factorial(i) for i in range(8)))
    smaller("priors", "near factors", 8*(1+F(27, 10))+F(512, 2**1600), 30)
    # log 32 < 4. The remote product has exponent below -6D.
    smaller("priors", "remote product", 2+8*(4-800), -6*1001)
    smaller("priors", "atom budget with normalization slack", F(31, 1000), F(1, 10))
    smaller("priors", "filtered degree", F(42, 32), 2)
    smaller("priors", "total interpolated degree", 1+F(42, 32), 4)
    qtail = F(20, 21)
    tail = 3*ut*qtail
    smaller("priors", "exceptional precision tail", 1, tail, True)
    smaller("priors", "Gaussian clipping exponent", 5, F(25, 2)/F(3, 2)**2)
    density = F(1, 10) + (F(61, 10)/18)**2/2
    smaller("priors", "density", density, F(16, 100), True)
    prob = F(17, 100)
    smaller("priors", "class integration", F(16, 100), prob)
    smaller("priors", "relative entropy power", prob, 2)
    smaller("priors", "exceptional precision Hoeffding", F(1, 10), 1-4*F(6, 100))
    smaller("priors", "exceptional sigma truncation", F(1, 10), 2*F(6, 100))
    smaller("priors", "damping gradient Hoeffding", F(8, 100), 1-4*F(15, 100))
    smaller("priors", "damping truncation", F(8, 100), F(15, 100))
    smaller("priors", "damping derivative exponent", 2, 6*ut)
    # e < 11/4. This leaves an exponential margin for the -2 in 2k-2.
    smaller("priors", "small damped coordinates", F(51, 100)**20*F(11, 4)**13, 1)

    # These absolute checks also cover X fixed at A, which does not
    # tend to infinity for every choice of the prescribed accuracy.
    smaller("priors", "density prefactor after damping", 1, F(10**5, 18*3*2*3))
    # D*=log(2+X) <= log X+1, so the last 3 bounds e^0.16.
    smaller("priors", "length .1 interval", 10, 1+F(A_log,100))
    # An independent weak-tail bound by the normal exponential moment:
    # E[G^2 exp(G^2/3)] = 3 sqrt(3) < 6.
    alt_clip = F(25, 3)/F(3, 2)**2
    smaller("priors", "weaker Gaussian exponent suffices", 3, alt_clip)
    smaller("priors", "Gaussian near constant vs half budget", 2*6*F(3, 2)**2, 1+(alt_clip-3)*A_log)
    smaller("priors", "outer-node second moment vs half budget", 2*9, A_log)
    # Norm^2 of the weak target is 2+(d-1)/(d+1), strictly below 3.
    # Phi(-sqrt(3)) >= length([sqrt(3),2])*exp(-2)/sqrt(2*pi).
    smaller("value", "Gaussian interval width", 3, F(7, 4)**2)
    smaller("value", "Gaussian exponential upper bound", F(11, 4)**2, 8)
    smaller("value", "Gaussian normalization upper bound", 2*F(22, 7), 3**2)
    smaller("value", "Gaussian projection", F(1, 100), F(1, 4*8*3))
    # Summing 2d independent Gaussian components and dividing by sqrt(2d).
    exact("value", "lifted squared mean coefficient after division", F(8**2*2,2), 64)
    exact("value", "normalized variance", F(2,2), 1)
    exact("value", "terminal coefficient cancellation", -8+6*F(8,6), 0)
    exact("value", "strong table coefficient", (8-5*F(8,6))/(2+F(8,6)), F(2,5))
    smaller("value", "strong conditional threshold", F(14,100)**2*2*F(22,7), F(2,5)**2)
    exact("value", "strong slack", F(14,100)-F(13,100), F(1,100))
    exact("value", "weak slack", F(2,100)-F(1,100), F(1,100))
    exact("value", "value gap", F(13,100)-F(2,100), F(11,100))
    # a^2 = A(1+Ns^2)/n > 3 A s^2 and A>=1+log A.
    smaller("value", "gap exceeds twice accuracy", 2**2, F(11,100)**2*3*(1+A_log))
    smaller("value", "Taylor uniformity", 3*F(2,100), 1)
    exact("value", "first count exponent", F(1,100*8), F(1,800))
    exact("value", "second count exponent", F(1,200*24*8), F(1,38400))
    exact("value", "qualifying fraction in full group", F(1,200*48), F(1,9600))
    smaller("value", "qualifying B interval fraction", F(1,9600), F(1,48))
    Q = 10**9
    smaller("value", "sampled sum of fractions", F(4,4*Q)/F(1,100)**2, F(1,9600))
    # For large n, Q*n/X<=q<=2*Q*n/X, log(e(1+3n/q))<=2D*.
    # Writing z=log X>=10^10, use D*<=2z and e^(.83z)>=(.83z)^4/24.
    count_ratio = F(8*Q*24, A_log**3)/(1-prob)**4
    smaller("value", "entropy ratio uniform in X", count_ratio, F(1,10**8))
    smaller("value", "count union slack", F(1,10**8)+F(1,10**6), F(1,38400))
    # nX^-2/(10^-6 nX^-.17)<=10^6 exp(-1.83z). log 2 term is o(1).
    smaller("value", "change of measure", F(2*10**6, A_log**2)/(2-prob)**2, F(1,1000))
    smaller("value", "testing success", F(1,2), F(2,3)-2*F(1,100))

    # In p exponents R=p^(-1/16). Smaller errors have larger exponents.
    b = F(3, P)
    perturb = F(21, 100)
    rate = F(1, 20)
    gain = min(F(1, 4)-3*b, F(1, 2)-4*b, perturb-2*b)
    smaller("matrix", "preconditioned norm", rate, gain, True)
    smaller("matrix", "Neumann first-index tail", 1, 24*rate-2*b, True)
    smaller("matrix", "Neumann slope", 1, 24*rate)
    smaller("matrix", "bandwidth offset", 2-4, 0)
    exact("matrix", "bandwidth slope", 24*4, 96)
    smaller("matrix", "order comparison signal", 0, F(1, 2)-4*b)
    smaller("matrix", "order comparison perturbation", 0, perturb-2*b)
    # Formal coefficients: log n powers relative to 1000(r-1)+gamma.
    smaller("matrix", "weight-three and higher remainder", 1-2000+56*3, 100)
    smaller("matrix", "remainder slope", 56, 1000)
    smaller("matrix", "second-order residual", 1-1000+2, 100)
    smaller("matrix", "summed error with log slack", max(100, 1+1+55, 1+2+110)+10, 300)
    smaller("matrix", "inductive margin", 300, 1000)
    smaller("matrix", "entry cutoff", 96000+120+1, 100000)

    # Global posterior correction in U exponents, retaining sqrt(np).
    # Inverse norm U^6, field noise U^3 sqrt(np), mean U^9 sqrt(np).
    inv = 6
    raw = inv+3
    diag = inv+1      # Schur product applied to U sqrt(np)
    diagterm = 6+diag
    squareterm = 6+2*raw
    smaller("posterior", "global two-norm", max(diagterm, squareterm)-F(P, 2), 1)
    smaller("posterior", "global sup", max(diagterm-F(P, 2), squareterm-P), -P*perturb, True)
    # Distances above 96 obey l/4000 <= ceil(l/96)-1, since l<=96j
    # and j>=2. Truncating both exponents at M preserves this order.
    smaller("posterior", "far block ratio", F(96, 4000), F(1, 2))
    near = F(96, 4000)
    loss = F(25, 1000)
    smaller("posterior", "summed inverse blocks", D+P*near, D+P*loss)
    exact("posterior", "Frobenius block summation", 6+D/2, 7)
    exact("posterior", "inverse diagonal B term", 2*inv+7, 19)
    smaller("posterior", "weighted link", F(1, 4000), F(1, 1000))
    smaller("posterior", "weighted mean", 14, P*(F(1, 2)-loss))
    threshold = F(15, 100)
    smaller("posterior", "weighted precision", 6, P*(F(1, 2)-threshold))
    link = F(1, 1000)
    delta = threshold-loss
    powers2 = ((20, delta+F(1, 2)-link), (7, F(1, 2)-link), (29, 1-loss-link))
    powers_inf = ((20, delta-link), (7, -link), (29, 1-loss-link))
    smaller("posterior", "weighted two-norm", threshold, min(d-F(a, P) for a, d in powers2), True)
    smaller("posterior", "weighted sup", max(a-P*d for a, d in powers_inf), 15, True)
    smaller("posterior", "initial residual", 6+D+D/2, 10, True)
    smaller("posterior", "moment contraction", 21+D/2-F(P, 2), -F(3,2), True)
    # The worst affine constraint is attained at M=1 since 90>48.
    shrink = F(3,2)
    rounds = 60
    smaller("posterior", "terminal statistic at M=1", 21+10-shrink*(rounds+1), -P)
    smaller("posterior", "terminal decay slope", -shrink*rounds, -P)
    smaller("posterior", "remote linear forms at M=1", 6+10-shrink*(rounds+2), -P)
    exact("posterior", "B trial", 12+D/2, 13)
    smaller("posterior", "trial losses", max(6+2*19, 6+D+2*19, 15+12, 6+19), 50)

    # Negative controls are intentionally invalid proof substitutions.
    reject("old strong threshold", F(21,100)**2*6 < F(2,5)**2)
    reject("terminal amplification by sqrt(d)", 1 < (3*ut-F(1,2))*qtail)
    reject("old square-root filter", 1 < 3*ut/2)
    reject("old multiset size for four full groups", F(4,4*10**7)/F(1,100)**2 < F(1,9600))
    reject("too few Neumann terms", 1 < 21*rate-2*b)
    reject("two inverse costs on diagonal", 6+2*6+1-F(P,2) < -P*perturb)
    reject("old remote sup target", max(a-P*d for a,d in powers_inf) < 14)
    reject("too few correction rounds", 21+10-shrink*(20+1) < -P)
    reject("old cutoff exp(-S^5) from Gaussian tail", 5 < 6*ut)
    reject("old U layer dimension", ut >= 1)
    return {
        "checks": dict(counts), "total": sum(counts.values()),
        "strict_margins": margins, "rejected_substitutions": rejected,
        "powers_T_and_Y": [24, 8], "exceptional_tail_power": str(tail)
    }


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
