"""Exact finite identities for the two-channel contour argument.
No distributional/asymptotic claim is tested by finite algebra.
"""
import json
from fractions import Fraction as F
from math import ceil
from random import Random

rng=Random(479120)
def q():
    return F(rng.randrange(-6,7),rng.randrange(1,7))

def dot(u,v):
    assert len(u)==len(v)
    return sum(a*b for a,b in zip(u,v))

def mat(T,x):
    return [dot(r,x) for r in T]

def dual(T):
    return list(zip(*T))

def vec(n):
    return [q() for _ in range(n)]


def mul(M,j):
    return M[0]*j[0]-M[1]*j[1],M[0]*j[1]+M[1]*j[0]

def cmvec(u,v,t):
    return [(x,t*y) for x,y in zip(u,v)]

def cdot(u,v):
    a=[mul(x,y) for x,y in zip(u,v)]
    return tuple(map(sum,zip(*a)))

def cmat(T,v):
    return [tuple(dot(row,w) for w in zip(*v)) for row in T]

def creal2(loss,mu):
    return (loss-mu[0])**2-mu[1]**2

def check_contour(out,mats):
    # d, m vary, the two channels always share their physical vertices.
    d=len(mats[0])
    a,b=vec(d),vec(d+1)
    x,y=vec(d),vec(d+1)
    beta,t=q(),q() or F(1,5)
    g,h,w=q(),q(),q()
    A=cmvec(a,x,t)
    B=cmvec(b,y,t)
    original=dot(a,a)+dot(b,b)+(g-beta*b[-1])**2+(h-w*b[0])**2
    shifted=cdot(A,A)[0]+cdot(B,B)[0]+creal2(g,mul((beta,t),B[-1]))+creal2(h,(w*b[0],w*t*y[0]))
    H=dot(x,x)+dot(y,y)+w*w*y[0]**2
    f=Q1=Q2=F(0)
    v4=y[-1]**2
    for T in mats:
        l,z=q(),q()
        c=dot(a,mat(T,b))
        e=dot(x,mat(T,y))
        original+=(z-l*c)**2
        shifted+=creal2(z,cdot(A,cmat([[l*r for r in row] for row in T],B)))
        v4+=l*l*e**2
        Tx,Ty=mat(dual(T),x),mat(T,y)
        D=dot(Tx,Tx)+dot(Ty,Ty)
        H+=l*l*D-2*l*z*e
        f+=l*l*(dot(Tx,b)**2+dot(a,Ty)**2-D)
        Q1+=2*l*l*c*e
        Q2+=2*l*l*dot(Tx,b)*dot(a,Ty)
    target=b[-1]**2-2*g*y[-1]+4*beta*b[-1]*y[-1]+beta**2*y[-1]**2
    predicted=t*t*(H+f+Q1+Q2+target)-t**4*v4
    assert original-shifted==predicted
    out['exact_contour']+=1
    if Q1!=Q2:
        assert original-shifted!=predicted+t*t*(Q1-Q2)
        out['invalid_scalar_shortcuts']+=1

def check_q(out,T):
    # Expand both actions at one vertex using the same list of forms.
    a=vec(len(T))
    u=[vec(len(T[0])) for _ in range(4)]
    v=[vec(len(T[0])) for _ in u]
    ds=[q()**2 for _ in u]
    J=range(len(u))
    I=range(len(a))
    U,V=[mat(T,x) for x in u],[mat(T,x) for x in v]
    forms=[[sum(ds[j]*V[j][b]*dot(T[c],u[j]) for j in J) for c in I] for b in I]
    assert mat(forms,a)==[sum(ds[j]*dot(a,U[j])*V[j][b] for j in J) for b in I]
    assert mat(dual(forms),a)==[sum(ds[j]*dot(a,V[j])*U[j][b] for j in J) for b in I]
    out['both_actions']+=2

def maps(d):
    T=[[0]*(d+1) for _ in range(d)]
    for i in range(d):
        T[i][i]=1 if i==0 else 2
        T[i][i+1]=-1 if i==d-1 else -2
    return [[r if (i<d//2)==first else [0]*(d+1) for i,r in enumerate(T)] for first in (True,False)]

def run():
    out={k:0 for k in ('exact_contour','invalid_scalar_shortcuts','both_actions','midpoint','bad_midpoint','edge_identity','degree','tail_scale')}
    for d in (2,4,6,8):
        T1,T2=maps(d)
        row=[2*i+1 for i in range(d)]
        column=list(range(0,2*d+1,2))
        for i,l in enumerate(row):
            for j,r in enumerate(column):
                if T1[i][j]: assert max(l,r)<=d
                if T2[i][j]: assert min(l,r)>=d
                assert not (T1[i][j] and T2[i][j])
                out['midpoint']+=1
        # Keeping layer d active leaves a nonzero first-half channel.
        assert any(mat(T1,[int(l==d) for l in column]))
        out['bad_midpoint']+=1
        for _ in range(24):
            check_contour(out,[T1,T2])
            for T in (T1,T2,dual(T1),dual(T2)): check_q(out,T)
    # Minimal counterexample to the scalar identity within the allowed
    # incidence map, on rows 1,2 and columns 0,2 of a length-4 chain.
    T=maps(4)[0]
    a,x=[1,0,0,0],[0,1,0,0]
    b,y=[1,0,0,0,0],[0,0,1,0,0]
    assert dot(a,mat(T,b))*dot(x,mat(T,y))==-2
    assert dot(x,mat(T,b))*dot(a,mat(T,y))==0
    out['edge_identity']+=1
    # Single-scale Chebyshev degree and damping exponents.
    for L in range(3,501):
        j=L//2
        assert 4*j+L<4*L
        assert 4*j*1000>=300*L
        out['degree']+=1
    for M in range(1,257):
        assert 4*240*M+2<=1000*M<10**6*M
        assert 30*M-2>15*M
        out['tail_scale']+=1
    out['eta_checks']=0
    for l in range(1,257):
        eta=F(l,512)
        p=7+eta
        b=(5+eta)/2
        rho=p-b
        theta=eta/500
        assert rho==1+p/2
        white=max(1-b/2,2-rho/2,3-rho,4-p,3+(1-p)/2,4+(1-p-rho)/2)
        assert white==-eta/2
        assert white+4*theta < -eta/4
        assert 7+eta/4+5*theta-p == -37*eta/50 < -eta/2
        assert 5*theta<eta/4
        for M in (1,2,99,1024,100001):
            h=ceil(M/(2*eta))
            assert 4*240*h+2 <= 1000*h < 10**6*h
            assert theta*(10**6*h-1)>p*M
            assert 240*h*eta/4-2>2*p*M
            J=ceil(80*M/eta)+2
            assert 2*eta*J/5-3>2*p*M
        out['eta_checks']+=1
    assert out['invalid_scalar_shortcuts']>50
    print(json.dumps(out,sort_keys=True))

if __name__=='__main__':
    run()
