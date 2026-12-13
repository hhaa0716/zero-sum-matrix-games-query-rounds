"""Finite exact tests of the saddle lift and the linear-field interpolation.
Only Python's standard library is required. No asymptotic claim follows from these tests.
"""
from fractions import Fraction as F
from itertools import product
import json

def saddle(a,b,c,d):
    # maximize in p, minimize in q, both on [0,1].
    t=a-b-c+d
    ps=[F(0),F(1)]
    qs=[F(0),F(1)]
    if t:
        for arr,m in ((ps,d-c),(qs,d-b)):
            if 0<=m/t<=1:
                arr.append(m/t)
    p=max(ps,key=lambda p:min(c+(a-c)*p,d+(b-d)*p))
    q=min(qs,key=lambda q:max(b+(a-b)*q,d+(c-d)*q))
    return p,q

def lift_check():
    checked=0
    bad_sign=0
    for vals in product(range(-1,2),repeat=4):
        a,b,c,d=map(F,vals)
        for mult in (F(-2),F(-1),F(1),F(2)):
            # One exceptional term mult * p * (1-q).
            # x=p, y=1-q are the projected coordinates.
            p,q=saddle(a,b+mult,c,d)
            x,y=p,1-q
            mu,lam=mult*x,mult*y
            def inner(u,v):
                return u*v*a+u*(1-v)*b+(1-u)*v*c+(1-u)*(1-v)*d
            def gain(u,v,X,Y,L,T):
                return inner(u,v)+mult*X*Y+L*(u-X)+T*(1-v-Y)
            target=inner(p,q)+mult*p*(1-q)
            assert target==gain(p,q,x,y,lam,mu)
            for i,j,k in product([F(0),F(1)],repeat=3):
                assert gain(i,q,j,y,lam,k*mult)<=target
                assert gain(p,i,x,j,k*mult,mu)>=target
                checked+=2
            if any(gain(p,i,x,j,k*mult,-mu)<target for i,j,k in product([F(0),F(1)],repeat=3)):
                bad_sign+=1
    assert bad_sign
    return {'corner_inequalities':checked,'reversed_dual_rejected':bad_sign}

def interpolation_check():
    # Unit intervals, strongly convex-concave regularization of strength one.
    checks=0
    for f,g,B in product(map(F,[-20,-1,0,1,20]),map(F,[-20,-1,0,1,20]),map(F,[-2,-1,1,2])):
        def root(t):
            # KKT p=clip(f+tBq), q=clip(-g-tBp)
            c=t*B
            clip=lambda u:max(F(0),min(F(1),u))
            ps=[F(0),F(1),clip(f),clip(f+c),clip((f-c*g)/(1+c*c))]
            for p in ps:
                q=clip(-g-c*p)
                if p==clip(f+c*q):
                    return p,q,c*p*q+f*p+g*q+(q*q-p*p)/2
            raise ValueError("no saddle")
        points=[root(F(i,24)) for i in range(25)]
        for (x,y,v),(u,w,z) in zip(points,points[1:]):
            assert x*B*w <= 24*(z-v) <= u*B*y
            assert (x-u)**2+(y-w)**2 <= F(2,24**2)*B*B
            checks+=1
    return {'interpolation_steps':checks}

if __name__=='__main__':
    print(json.dumps({**lift_check(),**interpolation_check()},sort_keys=True))

