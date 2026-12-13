"""Exact grouped checks of the signed Walsh game, including inactive columns."""
from fractions import Fraction as F
from itertools import product
import json

def wal(i,j):
    return 1-2*((i&j).bit_count()%2)

def run():
    out=dict(games=0,rows=0,columns=0,inactive=0,omit_aux=0,flip_core=0,
             wrong_normalization=0,broken_cycle=0)
    for m,Q,eta,case in product((2,4,8),(64,128),(F(1),F(1,2),F(1,4)),range(4)):
        K,R=4*m,4*Q
        g,a,beta=F(2,Q),F(1,2),eta/4
        I,J=range(m),range(K)
        H=[[wal(i,j) for j in I] for i in I]
        W=[[wal(k,t) for t in J] for k in J]
        # Specify exact integer counts on each cyclic slice.
        S=[1 if (j*j+case*j+case)%5<3 else -1 for j in I]
        if case==3:S=[1 if j%2==0 else 0 for j in I]
        ci=[sum(H[i][j]*S[j] for j in I) for i in I]
        # xi_i(k,r) is +1 for r<count[i][k] and -1 elsewhere.
        count=[[R//2+ci[i]+W[k][i+1] for k in J] for i in I]
        assert all(0<c<R for row in count for c in row)
        z=[[F(2*c-R,R) for c in row] for row in count]
        y=[sum(row)/K for row in z]
        theta=[sum(H[i][j]*y[i] for i in I)/(a*beta) for j in I]
        assert theta==[F(2*m,R)*s/(a*beta) for s in S]
        sign=[int(t>0)-int(t<0) for t in theta]
        w=1/(1+beta*sum(map(abs,theta))/m)
        val=g*(1-w)
        sig=(-1,1)
        col={(j,s):w*beta*abs(theta[j])/m if s==sign[j] else F(0)
             for j in I for s in sig}
        assert sum(col.values())+w==1 and w>0
        d=[w*g*sum(H[i][j]*sign[j] for j in I)/(a*m) for i in I]
        h=[sum(d[i]*z[i][k] for i in I) for k in J]
        b={t:-sum(W[k][t]*h[k] for k in J)/K for t in range(1,K)}
        T=2*m*R+2*(K-1)*(R//4)
        act={(i,s):F(1,T)+s*d[i]/(2*R) for i in I for s in sig}
        aux={(t,s):F(1,T)+s*b[t]/(2*(R//4)) for t in b for s in sig}
        assert min([*act.values(),*aux.values()])>=0
        assert R*sum(act.values())+(R//4)*sum(aux.values())==1
        # Each core block has left-regular and right-regular circular
        # signs. Explicitly tabulate its row and column sums once.
        def cycle(v):
            n=(1+v)*Q/2
            assert n.denominator==1 and 0<n<Q
            bit=[1 if q<n else -1 for q in range(Q)]
            # Translation permutes offsets for either a row or column.
            assert F(sum(bit),Q)==v
            return F(sum(bit),Q)
        means={v:cycle(v) for v in (g,g-a,g+a)}
        # Each translated row sees every external coordinate once
        # in the uniform external law. Each core group is uniform too.
        for i,tau in act:
            pay=tau*w*y[i]+sum(p*means[g-tau*s*a*H[i][j]] for (j,s),p in col.items())
            assert pay==val
            out['rows']+=R
        for t,tau in aux:
            pay=tau*w*F(sum(W[k][t] for k in J),K)+sum(col.values())*means[g]
            assert pay==val
            out['rows']+=R//4
        for k in J:
            # For every r, r+u runs through all R residues. Deduce
            # the actual sign sum from count, not the target value.
            pay=sum(mass*tau*(2*count[i][k]-R) for (i,tau),mass in act.items())
            pay+=sum(mass*tau*W[k][t]*(R//4) for (t,tau),mass in aux.items())
            assert pay==val
            out['columns']+=R
        for (j,s),p in col.items():
            pay=sum(mass*R*means[g-tau*s*a*H[i][j]] for (i,tau),mass in act.items())
            pay+=sum(aux.values())*(R//4)*means[g]
            assert pay>=val and (not p or pay==val)
            if not p:
                assert pay>val
                out['inactive']+=Q
            out['columns']+=Q
        # All four incorrect substitutions must fail.
        assert any(v!=val for v in h)
        out['omit_aux']+=1
        assert any(tau*w*y[i]+sum(p*means[g+tau*s*a*H[i][j]] for (j,s),p in col.items())!=val for i,tau in act)
        out['flip_core']+=1
        assert w+m*sum(col.values())!=1
        out['wrong_normalization']+=1
        # At r=0 all xi are +1. Replacing every r+u by r removes
        # the cancellation supplied by the translation average.
        assert any(sum(d)+sum(b[t]*W[k][t] for t in b)!=val for k in J)
        out['broken_cycle']+=1
        out['games']+=1
    return out

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True))
