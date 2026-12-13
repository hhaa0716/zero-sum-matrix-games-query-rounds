"""Fourier prior, adaptive likelihood, scaling and rounding checks."""
import math as m
from fractions import Fraction as F
from itertools import product
import json
def main():
    results=dict(priors=0,matches=0,exposed_unmatched=0,likelihood_paths=0,scale_cases=0)
    for L in [1,2,3,4,7,11,32,61,127]:
        M=100*L
        u=[(i+.5)*m.pi/M for i in range(M)]
        v=[m.sin(t) for t in u]
        assert min(v)>=1/M
        f=[(m.sin(L*t)/m.sin(t))**2/(L*M) for t in u]
        w=[[c*(1+s*m.cos(4*L*t)) for c,t in zip(f,u)] for s in [1,-1]]
        assert min(w[0]+w[1])>=0
        assert all(abs(m.fsum(p)-1)<2e-12 for p in w)
        def diff(j):
            return m.fsum((a-b)*z**j for a,b,z in zip(*w,v))
        for j in range(0,L+1,2):
            assert abs(diff(j))<3e-12
            results['matches']+=1
        assert diff(1)/16<=-1/(10**4*L)
        if L<=7:
            assert abs(diff(2*L+2))>1e-11
            results['exposed_unmatched']+=1
        results['priors']+=1
    # Finite transcript experiment. The next affine bit is chosen from the past.
    for depth in range(1,10):
        mass=F(0);moment=F(0)
        for path in product([-1,1],repeat=depth):
            prob=F(1);norm=F(1);h=0
            for i,s in enumerate(path):
                intercept=F(2+h%5,8)
                slope=F((-1)**(h%2),128)
                p=intercept if s==1 else 1-intercept
                prob*=p
                norm*=1+4*slope**2/p**2 # squared modulus at 2i
                h=2*h+(s==1)
            mass+=prob;moment+=norm*prob
            results['likelihood_paths']+=1
        assert mass==1 and moment<=(1+F(32,128**2))**depth
    for e in [760,920,1120,1800,3000]:
        N=1<<e; ln=e*m.log(2); L=m.ceil(40*ln)
        for r in [0,1,2,e//20,e//9,e//8,e//6]:
            eta=F(1,1<<r)
            z=int(F(N,10**36)*eta**4/L**3)
            k=1<<(z.bit_length()-1)
            # Monotone comparison in log coordinates, exact integer ceilings.
            t=m.log(2e-5)+m.log(eta)-.5*(m.log(k)+m.log(ln))
            l=1
            while -m.log(4*((1<<(l+1))-l-2))>t:l+=1
            g=F(1,4*((1<<(l+1))-l-2))
            K=1<<(int(10**5*k*l/eta)-1).bit_length()
            R=int((1-eta/4)*N/K)
            assert F(N,1)/(1+eta/2)+16*l*(k*R+K)<=N
            assert K*R+eta*N/16+16*k*l<=N
            assert F(1,K*R)<=(1+eta)/N
            assert (g*eta/(4*8*10**4*L))**2*N>1
            results['scale_cases']+=1
    return results
if __name__=='__main__':print(json.dumps(main(),sort_keys=True))
