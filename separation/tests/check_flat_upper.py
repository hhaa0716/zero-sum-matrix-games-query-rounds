"""Check the deficit learner and the vertex sampling bound over rational games."""
from fractions import Fraction as F
from itertools import product, permutations
import json

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def play(A,x,y):
    return sum(xi*dot(row,y) for xi,row in zip(x,A))

def run():
    counts = dict(nonlinear=0, regrets=0, reversed_sign_detected=0, vertices=0)
    for a,b,c in product(range(1,21),range(21),range(15)):
        s,t,v=F(a,20),F(b,20),F(c,3)
        p=s*s
        rhs=p*v/(1+v*s)
        assert (t-s)**2/s+v*t*t>=rhs>=p*v-p*s*v*v
        h=s/(1+v*s)
        assert (h-s)**2/s+v*h*h==rhs
        counts['nonlinear']+=1
    for n in [2,3]:
        u=[F(1,n)]*n
        for eta in (F(1,10),F(1,2),F(3,4),F(1)):
            b=[(1+eta)*v for v in u]
            k=1//b[0]
            vertex= [b[0]]*k
            if k<n:vertex+=[1-k*b[0]]+[F(0)]*(n-k-1)
            V=sorted(set(permutations(vertex)))
            for Aword in product(range(2), repeat=n*n):
                A=[Aword[i*n:(i+1)*n] for i in range(n)]
                for j,x in enumerate(V):
                    p=[(t-v)/eta for t,v in zip(b,x)]
                    assert sum(p)==1 and min(p)>=0
                    y=V[(j+1)%len(V)]
                    xs=V[(j-1)%len(V)]
                    ys=x
                    q=[(t-v)/eta for t,v in zip(b,y)]
                    ps=[(t-v)/eta for t,v in zip(b,xs)]
                    qs=p
                    row=0
                    col=0
                    second=0
                    for i,l in product(range(n),repeat=2):
                        z=n*n*xs[i]*(y[l]-u[l])*A[i][l]
                        assert abs(z)<=2
                        second+=z*z/(n*n)
                        row+=(p[i]-ps[i])*y[l]*A[i][l]
                        col+=x[i]*(q[l]-qs[l])*(1-A[i][l])
                    assert second<=2*eta
                    counts['vertices']+=1
                    v=play(A,x,y)
                    assert play(A,xs,y)-v==eta*row
                    assert v-play(A,x,ys)==eta*col
                    counts['regrets']+=2
                    counts['reversed_sign_detected']+=int(row!=0)+int(col!=0)
    assert counts['reversed_sign_detected']>0
    print(json.dumps(counts,sort_keys=True))

if __name__=='__main__':run()
