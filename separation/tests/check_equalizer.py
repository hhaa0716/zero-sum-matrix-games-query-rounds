"""Deterministic consistency checks for the preconditioned equalizer note."""
from math import sqrt, asin, sin, comb
from random import Random

rng = Random(260913)
def transpose(A): return list(map(list,zip(*A)))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mv(A,x): return [dot(row,x) for row in A]
def mm(A,B): return [mv(transpose(B),row) for row in A]
def mul(c,A): return [[c*v for v in row] for row in A]
def eye(n): return [[float(i==j) for j in range(n)] for i in range(n)]
def vec(x,y,c=1): return [a+c*b for a,b in zip(x,y)]
def add(X,Y,c=1): return [vec(a,b,c) for a,b in zip(X,Y)]
def outer(x,y): return [[a*b for b in y] for a in x]
def norm(x): return sqrt(dot(x,x))
def scaled(s,x): return [s*a for a in x]
def fro(A): return sqrt(sum(dot(row,row) for row in A))
def block(A):
    n=len(A)
    return [[0]*n+r for r in A]+[scaled(-1,r)+[0]*n for r in transpose(A)]
def inverse(A):
    n=len(A)
    X=[r+e for r,e in zip(A,eye(n))]
    for i in range(n):
        j=max(range(i,n),key=lambda j:abs(X[j][i]))
        X[i],X[j]=X[j],X[i]
        X[i]=scaled(1/X[i][i],X[i])
        for j in range(n):
            if i!=j: X[j]=vec(X[j],X[i],-X[j][i])
    return [r[n:] for r in X]
def polynomial(t):
    # Coefficients of r_t and p_t.
    a=[0]*(t+1)
    for j in range(t+1):
        for k in range(t-j+1):
            a[j+k]+=(-1)**(j+k)*comb(2*t+1,2*j+1)*comb(t-j,k)/(4**(j+k)*(2*t+1))
    assert a[0]==1
    return a,[-v for v in a[1:]]
def peval(a,u):
    y=0
    for v in reversed(a): y=y*u+v
    return y

for t in range(1,15):
    a,_=polynomial(t)
    for k in range(1,401):
        u=k/100
        assert abs(peval(a,u)-sin((2*t+1)*asin(sqrt(u)/2))/((2*t+1)*sqrt(u)/2))<1e-6

for trial in range(300):
    n=rng.choice([2,3,5,7,11])
    g=[1/sqrt(n)]*n
    I=eye(n); Id=eye(2*n); P=add(I,outer(g,g),-1)
    def action():
        x=[rng.uniform(.2,1) for _ in range(n)]
        return scaled(1/dot(g,x),x)
    x,y,x0=action(),action(),action()
    v=rng.uniform(-.25,.25)
    def randmat():
        return [[rng.uniform(-1,1) for _ in range(n)] for _ in range(n)]
    F=mm(mm(add(I,outer(g,x),-1),randmat()),add(I,outer(y,g),-1))
    M=add(mul(.7/(sqrt(n)*max(abs(a) for r in F for a in r)),F),mul(v,outer(g,g)))
    assert norm(vec(mv(M,y),g,-v))<1e-12
    assert norm(vec(mv(transpose(M),x),g,-v))<1e-12
    def G(A):return block(mm(mm(P,A),P))
    L=rng.uniform(.05,1)
    E=randmat(); M0=add(M,E,L/fro(E))
    G0=G(M0); G1=G(M); D=inverse(add(mul(L,Id),G0)); H=mm(D,G1)
    f=scaled(-1,mv(P,mv(M,g)))+[0]*n; h=mv(D,f)
    ws=[0]*n+mv(P,y); assert norm(vec(mv(G1,ws),f,-1))<1e-12
    c=max(norm(x),norm(y),norm(x0))
    for t in [1,2,3,5,8]:
        _,p=polynomial(t)
        z=mv(transpose(H),h); Q=mm(transpose(H),H)
        w=[0]*(2*n)
        for a in reversed(p): w=vec(mv(Q,w),z,a)
        wb=vec(w,vec(h,mv(H,w),-1))
        e=vec(w,ws,-1)
        res=mv(G1,vec(wb,ws,-1))
        assert norm(mv(H,e))<=2*c/(2*t+1)+1e-9
        assert norm(vec(res,mv(add(mul(L,Id),add(G0,G1,-1)),mv(H,e)),-1))<1e-9
        assert norm(res)<=4*c*L/(2*t+1)+1e-9
        a=dot(x0,mv(M,vec(g,mv(P,wb[n:]))))
        assert abs(a-v)<=2*c*norm(res)+1e-9
print("5600 polynomial evaluations and 1500 conditioned systems passed.")

