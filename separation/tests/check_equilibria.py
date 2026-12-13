"""Small exact checks for the bimatrix reductions. Only the standard library.

All payoffs in the two-player tests are in integer units of 1/U. The
quadratic irrational in the Nash construction is compared by squaring
with sign checks. The finite tests examine deterministic implications on
the specified good events, not the probability of those events.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

U = 102400
H = U // 32                  # h = 1/32, slack xi = 8h
ETA = 1                      # h^2/100
I = range(2)
T = tuple(product((0, U//2, U), repeat=4))
P = ((0,2), (1,1), (2,0))   # x or y, scaled by 2


def compositions(m, d):
    if d == 1:
        yield (m,)
    else:
        for k in range(m+1):
            for tail in compositions(m-k,d-1):
                yield (k,)+tail

def tr(a):
    return (a[0],a[2],a[1],a[3])

def against(a,y):
    d=sum(y)
    pay=tuple(a[2*i]*y[0]+a[2*i+1]*y[1] for i in I)
    if any(z % d for z in pay): return tuple(Q(z,d) for z in pay)
    return tuple(z//d for z in pay)

def le0(a,b):
    """Exact test a+b*(3-sqrt(5))/2 <= 0."""
    n=2*a+3*b
    if b>=0:
        return n<=0 or n*n<=5*b*b
    return n<0 and n*n>=5*b*b

def support_regret(u,x):
    return max(u)-min(u[i] for i in I if x[i])

def check():
    counts=Counter()
    for A in T:
        for w in compositions(4,4):
            x,y=(tuple(z[t]+z[t+1] for t in (0,2)) for z in (w,tr(w)))
            real=sum(a*b for a,b in zip(A,w))//4
            r=max(against(A,y))-real
            c=max(against(tr(tuple(U-a for a in A)),x))-(U-real)
            gap=max(against(A,y))-min(against(tr(A),x))
            assert r+c==gap
            counts["correlated_records"]+=1
            # The identity can fail if gains are clipped before addition.
            counts["reject_clipped_gains"]+=int(max(0,r)+max(0,c)!=gap)

    for R,C in product(T,repeat=2):
        for i,j,b in product(I,repeat=3):
            if C[2*i+j]<max(C[2*i:2*i+2]) or R[2*b+j]<max(R[j],R[2+j]):
                continue
            row2=2*max(R[j],R[2+j])-R[2*i+j]-R[2*b+j]
            col2=max(C[2*i+k]+C[2*b+k] for k in I)-C[2*i+j]-C[2*b+j]
            assert max(row2,col2)<=U
            counts["half_threshold"]+=1
            counts["tight_half"]+=int(max(row2,col2)==U)
            counts["reject_unmixed_row"]+=int(max(C[2*b:2*b+2])-C[2*b+j]>U//2)

        for x,y in product(P,repeat=2):
            r,c=against(R,y),against(tr(C),x)
            if max(r)<=U//2+2*ETA and max(c)<=U//2+2*ETA:
                assert max(support_regret(r,x),support_regret(c,y))<=U//2+2*ETA
                counts["crossed_minimizers"]+=1
            # R-C has twice the normalized zero-sum gap. Swapping players
            # and transposing maps the column case into this same loop.
            A=tuple(a-b for a,b in zip(R,C))
            if max(against(A,y))-min(against(tr(A),x))>2*ETA:
                continue
            base=sum(x[i]*r[i] for i in I)//2
            if le0(max(r)-base+2*H,-U):  # no high estimate can occur
                continue
            for b in I:
                if max(r)-r[b]>2*H:
                    continue
                cy=against(C,y)[b]
                assert le0(-cy-4*H-2*ETA,U)
                for d in I:
                    if C[2*b+d]!=max(C[2*b:2*b+2]):
                        continue
                    for a in I:
                        old=r[a]-r[b]
                        new=R[2*a+d]-R[2*b+d]
                        assert le0(old-2*H,new-old-U)
                    col=C[2*b+d]-cy
                    assert le0(col-8*H,-col-U)
                    counts["bbm_high_regret"]+=1
    assert le0(0,0) and le0(-1,2) and not le0(-1,3)
    # The exact BBM identity is alpha^2=3 alpha-1, hence
    # (1-alpha)(1-alpha+4h+2 eta)-alpha-xi
    # = (4h+2 eta-xi)-(4h+2 eta)alpha.
    assert le0(4*H+2*ETA-8*H,-4*H-2*ETA)

    for eps in (Q(1,5),Q(1,2),Q(3,4),Q(7,8)):
        for w in compositions(8,5):
            for queried in product((0,1),repeat=5):
                # On an unseen all-one row i, any unchanged joint output
                # has maximal row deviation exactly 1-x_i.
                wins=sum(bool(q) or 1-Q(a,8)<=eps for a,q in zip(w,queried))
                assert wins<=sum(queried)+1/(1-eps)
                counts["hidden_row_transcripts"]+=1
                counts["reject_strict_mass_test"]+=int(
                    any(not q and Q(a,8)==1-eps for a,q in zip(w,queried)))

    # Low-branch negative control. Crossed minimizers (row 0, column 1)
    # have zero gains, but crossing the two maximizers gives row regret 1.
    R=(0,0,U,0)
    assert support_regret(against(R,P[0]),P[-1])==0
    assert support_regret(against(R,P[-1]),P[-1])==U
    counts["reject_crossed_maximizers"]+=1

    # High-branch witnesses: p=(1-eta,eta), q=e_0, p_hat from 64 slots.
    # All perturbed slot frequencies below have positive sampling probability.
    # With C=0, retaining a low row could allow the restricted minimizing
    # player to choose it, violating the well-supported condition.
    for good,bad in product((U//2+H,3*U//4,U),(0,U//4,U//2-4*H)):
        R=(good,good,bad,bad)
        p=(U-ETA,ETA)
        exact=against(tr(R),p)
        assert good-min(exact)<=ETA and good>U//2
        for m in (1,2):
            ph=(64-m,m)
            pay=against(tr(R),ph)
            assert max(abs(a-b) for a,b in zip(pay,exact))<=H
            r=against(R,P[-1])
            kept=tuple(w if u>=U//2-3*H else 0 for w,u in zip(ph,r))
            assert kept==(64-m,0) and m*U<=2*H*64
            assert min(against(tr(R),kept))>=U//2-2*ETA-3*H
            assert support_regret(r,kept)<=U//2+3*H
            counts["wsne_pruning"]+=1
            counts["reject_omitted_pruning"]+=int(support_regret(r,ph)>U//2+8*H)
    assert all(counts.values())
    return dict(sorted(counts.items()))

if __name__=="__main__":
    print(json.dumps(check(),indent=2))
