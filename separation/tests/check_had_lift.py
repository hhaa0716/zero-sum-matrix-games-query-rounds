"""Exact compressed enumeration of the binary triangular lift. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import ceil
import json

def W(i,j):return (-1)**((i&j).bit_count())
def apply(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def micro(t):
    # Verify both margins of every actual signed 8-by-8 circulant.
    c=4*(1+t)
    assert c.denominator==1 and 0<=c<=8
    tab=[[1 if (j-i)%8<c else -1 for j in range(8)] for i in range(8)]
    assert all(F(sum(row),8)==t for row in tab)
    assert all(F(sum(col),8)==t for col in zip(*tab))
    return F(sum(tab[0]),8)
def test():
    mu={F(k,4):micro(F(k,4)) for k in range(-4,5)}
    out=dict(games=0,margin_cases=len(mu),rows=0,external=0,core=0,unused=0,
             reversed_x=0,omit_aux=0,flip_shift=0,cap_checks=0)
    for m,ell,eta,pattern in product((2,4,8),(10,13),(F(1,2),F(1,8)),range(3)):
        a=F(1,2);beta=eta/4
        K=1<<(ceil(10**5*m*ell/eta)-1).bit_length()
        assert 10**5*m*ell/eta<=K<2*10**5*m*ell/eta and K!=4*m
        N=ceil(2*K*K/(1-eta/4))
        R=int((1-eta/4)*N/K)
        assert R==2*K
        g=F(1,4*(2**(ell+1)-ell-2))
        A=range(ell);I=range(m);J=range(2*m);sg=(-1,1)
        B=[[F((i==j)-2*(j==i+1),4) for j in A] for i in A]
        y=[4*g*(2**(ell-i)-1) for i in A];x=y[::-1]
        assert sum(x)==sum(y)==1 and min(x)>0
        assert apply(B,y)==[g]*ell and apply(list(zip(*B)),x)==[g]*ell
        assert apply(B,x)!=[g]*ell
        out['reversed_x']+=1
        # Check binary core blocks before averaging over internal labels.
        for off in (-a,0,a):
            D=[[mu[B[i][j]+off] for j in A] for i in A]
            assert apply(D,y)==[g+off]*ell
            assert apply(list(zip(*D)),x)==[g+off]*ell
        H=[[W(i,j) for j in I] for i in I]
        signed=[(-1)**(((j+1)*(pattern+1))//2) for j in I]
        if pattern==2:signed[0]=0
        c=R*beta/(64*m)
        assert c.denominator==1
        centers=apply(H,signed)
        # xi_i(k,r)=+1 on an initial segment of count[i,k] residues.
        # Counts depend only on k mod 2m, so all remaining Walsh
        # frequencies vanish by pairing against a flipped high bit.
        counts=[[R//2+int(c)*centers[i]+W(k,i+1) for k in J] for i in I]
        assert all(0<t<R for row in counts for t in row)
        bar=[[F(2*t-R,R) for t in row] for row in counts]
        means=[sum(row)/(2*m) for row in bar]
        theta=[v/(a*beta) for v in apply(H,means)]
        assert theta==[F(t,16) for t in signed]
        sign=[1 if t>=0 else -1 for t in theta]
        w=1/(1+beta*sum(map(abs,theta))/m); val=(1-w)*g
        alpha={(j,s):w*beta*abs(theta[j])/m if s==sign[j] else F(0) for j in I for s in sg}
        assert sum(alpha.values())+w==1 and w>0
        d=[w*g*t/(a*m) for t in apply(H,sign)]
        h=[sum(d[i]*bar[i][k] for i in I) for k in J]
        b={t:-sum(h[k]*W(k,t) for k in J)/(2*m) for t in range(1,2*m)}
        pa=F(1,8*m*R);pu=F(3,8*(K-1))
        active={(i,s):pa+s*d[i]/(2*R) for i in I for s in sg}
        aux={(t,s):pu+s*b[t]/2 for t in b for s in sg}
        aux_total=sum(aux.values())+2*(K-2*m)*pu
        assert sum(active.values())*R+aux_total==1
        for (i,tau),p in active.items():
            pay=tau*w*means[i]+sum(u*(g-tau*s*a*H[i][j]) for (j,s),u in alpha.items())
            assert pay==val
        assert sum(alpha.values())*g==val
        out['rows']+=8*ell*(2*m*R+2*(K-1))
        for (j,s),p in alpha.items():
            pay=g*aux_total+sum(u*R*(g-tau*s*a*H[i][j]) for (i,tau),u in active.items())
            assert pay>=val and (not p or pay==val)
            out['core']+=8*ell
            if not p:
                assert (pay==val)==(s==sign[j])
                out['unused']+=8*ell
        for k in J:
            # Translation by u permutes residues at every r.
            pay=sum(p*tau*(2*counts[i][k]-R) for (i,tau),p in active.items())
            pay+=sum(p*tau*W(k,t) for (t,tau),p in aux.items())
            assert pay==val
        out['external']+=K*R
        assert any(z!=val for z in h)
        assert any(sum(d)+sum(v*W(k,t) for t,v in b.items())!=val for k in J)
        out['omit_aux']+=1;out['flip_shift']+=1
        cap=(1+eta)/N
        nrows=0
        for base,values,ngroups in ((pa,list(active.values()),2*m*R),
                                     (pu,[*aux.values(),pu],2*(K-1))):
            assert min(values)>=0 and max(values)<=base*(1+eta/4)
            for xi in x:
                num=ceil(base*xi*N/(8*(1+eta/2)))
                assert max(values)*xi/(8*num)<=cap
                nrows+=ngroups*8*num
                out['cap_checks']+=1
        ncols=K*R
        assert w/(K*R)<=cap
        for yi in y:
            num=ceil(eta*N*yi/(8*32*m))
            assert max(alpha.values())*yi/(8*num)<=cap
            ncols+=2*m*8*num
            out['cap_checks']+=1
        assert nrows<=N and ncols<=N
        out['games']+=1
    return out

if __name__=='__main__':print(json.dumps(test(),sort_keys=True))
