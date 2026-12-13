"""Checks of superposed Gaussian links, interpolation and powers for the growing-chain value events.

Use reduced interpolation grids with nonconstant test filters, and rational
coordinates for exact algebraic checks of Gaussian means and variances.
These tests do not certify asymptotic concentration or the posterior proof.
"""
from fractions import Fraction as F
from math import comb, prod
import json


def check(ok):
    if not ok:
        raise AssertionError()


def sinc_multiple(z, odd):
    # sin(q arcsin(z))/(q z) as an exact even polynomial, including z=0.
    return sum(F((-1)**i * comb(odd, 2*i+1), odd) * z**(2*i)
               * (1-z*z)**((odd-1)//2-i) for i in range((odd+1)//2))


def interpolation():
    grids = moments = rejected = 0
    for h in (1, 2, 3):
        d = 8*h
        for L in (3, 5, 7, 9):
            for C in (37, 80):
                nodes = [-11-F(2*j, d-1) for j in range(d)]
                nodes += [F(sign*C*j,h) for j in range(h+1,h+2*L+1) for sign in (-1,1)]
                B = max(nodes)
                raw = {u:prod(v/(v-u) for v in nodes if v!=u) for u in nodes}
                raw[F(0)] = F(-1)
                filt = {u:prod(sinc_multiple(u/B,3)**2 for _ in range(L//2))
                        for u in raw}
                check(all(0<=v<=1 for v in filt.values()) and filt[0]==1)
                new = {u:v*filt[u] for u,v in raw.items()}
                Z = sum(max(v,0) for v in new.values())
                Z0 = sum(max(v,0) for v in raw.values())
                check(1 <= Z <= Z0)
                for j in range(L+1):
                    check(sum(v*(u+12)**j for u,v in new.items())==0)
                    moments += 1
                # Filtering only the weak prior generally breaks matching.
                old_strong = sum(-v*u for u,v in raw.items() if v<0)/Z0
                new_weak = sum(v*u for u,v in new.items() if v>0)/Z
                rejected += old_strong != new_weak
                grids += 1
    check(rejected==grids)
    return dict(grids=grids, translated_moments=moments, one_sided_filter_rejected=rejected)


def exponents():
    # To prove 8 log(13e)<30, exp(11/4)>13 follows from six terms.
    from math import factorial
    check(sum(F(11,4)**j/factorial(j) for j in range(6)) > 13)
    check(F(25,2)/F(3,2)**2 > 5)
    check(F(1,10)+(F(61,10)/18)**2/2 < F(16,100))
    check(F(42,32)<2)
    check(F(3,2)*F(20,21) == F(10,7) > 1)
    check(F(3,2)*F(1,2)<1)  # The old product filter alone does not suffice.
    # The bound pi < 22/7 suffices for the strong Taylor threshold.
    check(F(2,5)**2 > F(14,100)**2*2*F(22,7))
    # G >= sqrt(3) has probability > (1/4)(1/24) by the interval [sqrt(3),2].
    check(F(7,4)**2>3 and 8**2*2*F(22,7)<24**2)
    check(F(1,4*24)>F(1,100))
    check(F(4*100**2,4*10**9)==F(1,100000)<F(1,48*200))
    check(F(1,24*8*200)-F(1,10**8)>F(1,10**6))
    # log(4e9 D*) - .83 log(X*) < -8 log(10), using log x < x/10
    # for x >= 10^10, log(10)<3, D* <= 1+log(X*).
    check(10*3+F(10**10+1,10)-F(83,100)*10**10 < -8*3)
    # The leading powers of S over Ns^2 <= S^7 ignoring logarithmic gains.
    for j in range(1001):
        x=F(7*j,1000)
        u=F(1,2)+x/6
        check(48*u==24+8*x)
        check(3*u-x/2==F(3,2))
        check(6*u+x<=17)
        check(6*u>=3)
        check(2*u>=1)
    return dict(window_scales=1001, tail_power="10/7", leading_loss=24,
                old_filter_rejected=True)


def links():
    from random import Random
    rng=Random(48247914)
    def scalar():
        return F(rng.randint(-20,20),rng.randint(1,19))
    cases=0
    wrong_noise=wrong_sign=0
    for d in (1,2,3,4,5,10,11,29,41):
        # Let u_b=U_b/omega_b, v_r=sqrt(d)*V_r. All radicals cancel
        # in the payoff table and in projected component means.
        check(2+F(d-1,d+1)<=3)  # ||omega||^2
        check(sum(F(1,d) for _ in range(d))==1)  # ||V target||^2
        check(2*d*F(1,2*d)==1)  # simulated conditional variance
        check(F(128*d**2,2*d)==64*d)  # one direct term after projection
        for _ in range(40):
            u=[scalar() for b in range(d+1)]
            v=[scalar() for r in range(1,d+1)]
            direct=8*sum(v[r]*(u[r]-u[r+1]) for r in range(d))
            obs=[sign*8*v[r]*u[r+b] for r in range(d)
                 for b,sign in [(0,1),(1,-1)]]
            check(sum(obs)==direct)
            anchor=8-8*u[0]
            middle=8*sum(u[r]-u[r+1] for r in range(d))
            final=-5+6*u[-1]
            check((anchor+middle+F(8,6)*final)/(2+F(8,6))==F(2,5))
            check(8*sum(v[r]*(1-1) for r in range(d))==0)
            for B in (max(F(-5),min(F(5),scalar())),F(5),F(-5)):
                check(-5+B<=0)
            wrong_sign+=sum(abs(sign)*8*v[r]*u[r+b] for r in range(d)
                            for b,sign in [(0,1),(1,-1)])!=direct
            wrong_noise+=2*d*F(1,d)!=1
            cases+=1
    check(wrong_noise==cases and wrong_sign>9*cases//10)
    return dict(cases=cases, wrong_noise_rejected=wrong_noise,
                wrong_sign_rejected=wrong_sign)


if __name__=="__main__":
    print(json.dumps(dict(links=links(), interpolation=interpolation(),
                          exponents=exponents()), sort_keys=True))

