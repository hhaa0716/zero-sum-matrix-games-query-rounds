"""Exact finite checks for the stopped-record proof. Python 3.11+, standard library.

Dynamic programming includes every stop-or-fresh-read binary decision tree
on a 2 x 2 input (fixed public tape), even those which revisit earlier rows
after observing other columns. A path is encoded by the set of its signed
replies. It has exactly the probability of that cylinder whenever feasible.
The two toy priors match through degree one, and the sizes are not intended
to demonstrate any asymptotic rate.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
import json

n = 2
theta = F(1, 4)
r = F(1, 8)
unit = r/4
root = (0,)*(n*n)
states = list(product((-1,0,1),repeat=n*n))
marks = list(product((0,1),repeat=n))
# Both priors have mean -unit. A zero atom occurs only under the second.
P = ({-unit:F(1)}, {-2*unit:F(1,2), F(0):F(1,2)})
bs = (-r, -2*unit, -unit, F(0), r)
assert sum(p*t for t,p in P[0].items())==sum(p*t for t,p in P[1].items())

def set_at(s,i,x):
    return s[:i]+(x,)+s[i+1:]

def read_counts(s):
    return [sum(x!=0 for x in s[a*n:(a+1)*n]) for a in range(n)]

@lru_cache(None)
def joint(s,b):
    return tuple(theta**sum(m)*(1-theta)**(n-sum(m))*prod(
        (1+x*b[k//n]*(m[k%n]-theta)/(1-theta))/2 for k,x in enumerate(s) if x)
        for m in marks)

@lru_cache(None)
def mass(s,b):return sum(joint(s,b))

@lru_cache(None)
def posterior(s,b):
    W = joint(s,b)
    return tuple(sum(w*m[j] for w,m in zip(W,marks))/sum(W) for j in range(n))

def potential(s,b):
    return prod(1+(w-theta)**2/(w+theta) for w in posterior(s,b))

def dpextrema(reward, forced=lambda s:False):
    # reward at a stop already includes its cylinder mass.
    @lru_cache(None)
    def visit(s):
        lo=hi=reward(s)
        if forced(s):return lo,hi
        for k,x in enumerate(s):
            if x:continue
            l0,h0=visit(set_at(s,k,-1));l1,h1=visit(set_at(s,k,1))
            lo=min(lo,l0+l1);hi=max(hi,h0+h1)
        return lo,hi
    return visit(root)

def policies(m):
    return 1 if m==0 else 1+m*policies(m-1)**2

def check():
    ratios=skips=attempts=wrong=prior_checks=drifts=0
    for b in product(bs,repeat=n):
        def reweighted(s):
            D = prod((1+16*theta*t*t)**v for t,v in zip(b,read_counts(s)))
            return mass(s,b)*potential(s,b)/D
        # The rational denominator is at most exp(16 theta H), so
        # this tests a stronger version of the required stopped estimate.
        assert dpextrema(reweighted)[1]==1
        for s in states:
            w=posterior(s,b)
            assert joint(s,b)[-1]==mass(s,b)*prod(w)
            for k,x in enumerate(s):
                if x:continue
                children=[set_at(s,k,v) for v in (-1,1)]
                assert sum(mass(t,b) for t in children)==mass(s,b)
                assert sum(reweighted(t) for t in children)<=reweighted(s)
                drifts+=1
            for i in range(n):
                ref=set_at(b,i,F(0));u=posterior(s,ref)
                a=[(v-theta)/(1-theta) for v in u]
                f=prod(1+b[i]*s[i*n+j]*a[j] for j in range(n))
                assert f*mass(s,ref)==mass(s,b)
                assert all(abs(w[j]-u[j])<=2*r*u[j] for j in range(n))
                assert sum(v*v for v in a)<=8*sum((v-theta)**2 for v in w)+32*r*r*n*theta*theta
                ratios+=1
        for i in range(n):
            ref=set_at(b,i,F(0));j=1-i
            for cutoff in (F(0),unit**2,2*unit**2):
                # For each tape, stopping by the other rows preserves
                # the endpoint likelihood identities even at random depths.
                good=lambda s: read_counts(s)[j]*b[j]**2>cutoff
                alt=set_at(b,i,r)
                assert dpextrema(lambda s:mass(s,alt),good)==(1,1)
                skips+=1
                # An incorrect stop using H may truncate one law sooner.
                k=i*n
                if b[i]**2>cutoff:
                    # Always read k, then read another cell unless stopped.
                    # One-read records occur under b but never under ref.
                    assert sum(mass(set_at(root,k,x),b) for x in (-1,1))==1
                    wrong+=1
                attempts+=1
    assert 0<wrong<attempts
    for i,other,prior,s in product(range(n),bs,P,states):
        ref=set_at((other,other),i,F(0));u=posterior(s,ref)
        a=[(v-theta)/(1-theta) for v in u]
        direct={v:p*mass(s,set_at(ref,i,v)) for v,p in prior.items()}
        bayes={v:p*prod(1+v*s[i*n+j]*a[j] for j in range(n)) for v,p in prior.items()}
        assert all(direct[v]*sum(bayes.values())==bayes[v]*sum(direct.values()) for v in prior)
        prior_checks+=1
    def prior_mass(s,prior):
        return sum(prod(prior[v] for v in b)*mass(s,b) for b in product(prior,repeat=n))
    # Maximize the total variation over all deterministic capped tapes.
    tv=[]
    for cap in range(n*n+1):
        reward=lambda s:abs(prior_mass(s,P[0])-prior_mass(s,P[1]))/2
        tv.append(dpextrema(reward,lambda s:sum(read_counts(s))>=cap)[1])
    assert tv[0]==tv[1]==tv[2]==tv[3]==0<tv[4]
    mu = [sum(v*v*p for v,p in prior.items()) for prior in P]
    assert tv[4] == (theta/(1-theta))**2*abs(mu[0]**2-mu[1]**2)/2
    return dict(policies=policies(n*n), states=len(states), likelihood_identities=ratios,
                conditional_posteriors=prior_checks, local_drift_bounds=drifts,
                stopped_tree_extrema=skips, rejected_total_charge_stops=wrong,
                optimal_tv_by_cap=list(map(str,tv)))

if __name__=='__main__':
    print(json.dumps(check(),sort_keys=True,indent=2))
