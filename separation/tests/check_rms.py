"""Exact finite regression checks for the diffuse-equilibrium slack reduction.
This script does not prove asymptotic concentration or the graph recursion.
"""
from fractions import Fraction as F
from itertools import product
import json
from random import Random
from collections import Counter
rng = Random(129)
def scale(a,x):return [a*t for t in x]
def add(*xs):return [sum(ts) for ts in zip(*xs)]
def sub(x,y):return add(x,scale(-1,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))/F(len(x))
def mv(A,y):return [dot(r,y)*len(y) for r in A]
def tr(A):return list(zip(*A))
def norm2(v):return dot(v,v)
def pos(v):return [max(F(0),x) for x in v]
def draw(n):return [F(rng.randint(-6,6),8) for _ in range(n)]
def center(x):return sub(x,[sum(x)/F(len(x))]*len(x))
out=Counter()
for n in (2,3,5,8):
    ones=[F(1)]*n
    for repeat in range(240):
        j=rng.randrange(n)
        k=rng.randrange(n)
        xstar=[F(n*(i==j)) for i in range(n)]
        ystar=[F(n*(i==k)) for i in range(n)]
        M=[draw(n) for _ in range(n)]
        M[j]=list(map(abs,M[j]))
        for i in range(n):M[i][k]=-abs(M[i][k])
        M[j][k]=0
        v=F(0); bstar=mv(tr(M),xstar); astar=scale(-1,mv(M,ystar))
        assert min(astar)>=0 and min(bstar)>=0 and dot(xstar,astar)==dot(ystar,bstar)==0
        R=[draw(n) for _ in range(n)]
        G=[sub(u,r) for u,r in zip(M,R)]
        b=list(map(abs,draw(n)))
        y=pos(draw(n)); y0=ones; u=center(draw(n)); ytilde=add(y0,u); t=draw(1)[0]
        w=sub(y,ytilde);r=add(mv(G,ytilde),mv(R,y),scale(-t,ones))
        mult=add(mv(tr(R),xstar),b,scale(-1,bstar))
        expected=v-t+dot(bstar,y)-dot(b,w)+dot(mult,w)
        assert dot(xstar,r)==expected
        out['dual_identity']+=1
        out['omit_signed_term_rejected']+=int(dot(xstar,r)!=expected+dot(b,w))
        L=F(rng.randrange(1,50)); eta=F(1,rng.randrange(1,12))
        def objective(u,y,t):
            yt=add(y0,center(u));w=sub(y,yt)
            r=add(mv(G,yt),mv(R,y),scale(-t,ones))
            return t+dot(b,w)+L*(norm2(w)+norm2(pos(r)))/2
        target=objective(u,y,t)
        assert target>=v-(norm2(xstar)+norm2(mult))/(2*L)
        assert objective(sub(ystar,y0),ystar,v)==v
        out['square_completion_and_comparator']+=1
        z=draw(n);yt=pos(sub(z,scale(eta,b)))
        assert dot(b,yt)==dot(sub(z,yt),yt)/eta
        out['last_step']+=1
        out['unprojected_rejected']+=int(dot(b,yt)!=dot(sub(z,yt),z)/eta)
        gu=center(add(scale(-1,b),scale(L,sub(mv(tr(G),pos(r)),w))))
        gy=add(b,scale(L,add(mv(tr(R),pos(r)),w)))
        gt=1-L*dot(ones,pos(r))
        du=draw(n);dy=draw(n);dt=draw(1)[0]
        h=F(1,10**9)
        def shifted(z):return objective(add(u,scale(z,du)),add(y,scale(z,dy)),t+z*dt)
        deriv=dot(gu,du)+dot(gy,dy)+gt*dt
        assert abs(deriv-(shifted(h)-shifted(-h))/(2*h))<=h*10**5
        out['gradient']+=1
        Gu=mv(G,u); H_u=add(u,center(mv(tr(G),Gu)),scale(dot(b,u),center(b)))
        assert dot(H_u,u)==norm2(u)+norm2(Gu)+dot(b,u)**2
        out['preconditioner']+=1
assert out['omit_signed_term_rejected']>0 and out['unprojected_rejected']>0
print(json.dumps(out,sort_keys=True))
