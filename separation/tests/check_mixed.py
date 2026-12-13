"""Finite exact checks for shared-address noise words and the block update.

Only deterministic polynomial identities are tested here. This does not
establish the martingale or asymptotic probability estimates.
"""
import itertools
import json

def matrix(n,m,f):
    return tuple(tuple(f(i,j) for j in range(m)) for i in range(n))
def transpose(a):
    return tuple(zip(*a))
def mul(a,b):
    t=transpose(b)
    return tuple(tuple(sum(x*y for x,y in zip(u,v)) for v in t) for u in a)
def prod(*terms):
    y=terms[0]
    for b in terms[1:]: y=mul(y,b)
    return y
def add(*terms):
    a=terms[0][1]
    return matrix(len(a),len(a[0]),lambda i,j:sum(s*b[i][j] for s,b in terms))
def eye(n):
    return matrix(n,n,lambda i,j:int(i==j))
def diag(d):
    return matrix(len(d),len(d),lambda i,j:d[i] if i==j else 0)
def vzero(n):
    return matrix(n,n,lambda i,j:0)
def ext(a):
    m,n=len(a),len(a[0])
    def f(i,j):
        if i<m<=j: return a[i][j-m]
        if j<m<=i: return a[j][i-m]
        return 0
    return matrix(m+n,m+n,f)
def sub(a,b):return add((1,a),(-1,b))

def mixed():
    # Fix the next address, with two channels and three additional
    # channel-address pairs. Zero marks a previously unread entry.
    E=ext(((1,0),))
    E2=mul(E,E)
    C=(0,1)
    cases=old=omit=0
    for h in C:
        for x,y,z in itertools.product((-2,0,2), repeat=3):
            rows=[None,None]
            rows[h]=(0,x)
            rows[1-h]=(y,z)
            X=[ext((row,)) for row in rows]
            D=[diag([sum(v!=0 for v in row)]+[int(v!=0) for v in row]) for row in rows]
            for xi in (-2,-1,1,2):
                Xn=list(X);Dn=list(D)
                Xn[h]=add((1,X[h]),(xi,E))
                Dn[h]=add((1,D[h]),(1,E2))
                def p2(a,b): return add((1,mul(X[a],X[b])),(-int(a==b),D[a]))
                for a,b,c in itertools.product(C, repeat=3):
                    def p3(Z,V):
                        return add((1,prod(Z[a],Z[b],Z[c])),
                                   (-int(a==b),mul(V[a],Z[c])),
                                   (-int(b==c),mul(Z[a],V[c])))
                    da,db,dc=[int(t==h) for t in (a,b,c)]
                    drift=add((da*dc*xi*xi,prod(E,X[b],E)))
                    lin=add((da,mul(E,p2(b,c))),(db,prod(X[a],E,X[c])),(dc,mul(p2(a,b),E)))
                    cen=add((da*db,mul(E2,X[c])),(db*dc,mul(X[a],E2)))
                    formal=add((xi,lin),(xi*xi-1,cen),(1,drift),
                               ((xi**3-2*xi)*da*db*dc,E))
                    actual=sub(p3(Xn,Dn),p3(X,D))
                    assert actual==formal
                    old+=int(sub(formal,drift)!=actual)
                    omit+=int(add((1,formal),(1,cen))!=actual)
                    cases+=1
    assert old and omit
    return dict(checks=cases,missed_old_edge=old,missed_variance=omit)

def block():
    # Scale the channel templates by a common denominator. They share
    # an internal column, so their left cross product does not vanish.
    T=(((1,-2,0),(0,0,0)),((0,0,0),(0,2,-1)))
    E=tuple(ext(t) for t in T)
    C=(0,1)
    checks=coeffs=without=noncomm=0
    for h in C:
        F=E[h];F2=mul(F,F)
        for x,y in itertools.product((-2,-1,1,2),repeat=2):
            vals=[0,0];vals[h]=y;vals[1-h]=x
            Z=add(*[(vals[i],E[i]) for i in C])
            D=add(*[(1,mul(U,U)) for U in E])
            P2=sub(mul(Z,Z),D)
            P3=add((1,prod(Z,Z,Z)),(-1,mul(Z,D)),(-1,mul(D,Z)))
            M2=add(*[(vals[a]*vals[b]-int(a==b),mul(E[a],E[b]))
                    for a,b in itertools.product(C,repeat=2)])
            M3=add(*[(vals[a]*vals[b]*vals[c]-int(a==b)*vals[c]-int(b==c)*vals[a],
                      prod(E[a],E[b],E[c])) for a,b,c in itertools.product(C,repeat=3)])
            assert M2==P2 and M3==P3
            noncomm+=int(mul(Z,D)!=mul(D,Z))
            def coefficients(A,B,k):
                p=[eye(5),A]
                for j in range(2,k+1):
                    p.append(sub(mul(A,p[-1]),mul(B,p[-2])))
                return p
            A=add((x,E[1-h]))
            B=mul(E[1-h],E[1-h])
            p=coefficients(A,B,7)
            q=coefficients(Z,D,7)
            for r in range(1,8):
                # Coefficient of G' - G = G (z y F - z^2 F^2) G'.
                terms=[(y,prod(p[j],F,q[r-1-j])) for j in range(r)]
                terms += [(-1,prod(p[j],F2,q[r-2-j])) for j in range(r-1)]
                assert add(*terms)==sub(q[r],p[r])
                coeffs+=1
            wrong=coefficients(Z,add((1,B),(1,diag([F2[i][i] for i in range(5)]))),2)
            without+=int(q[2]!=wrong[2])
            checks+=1
    assert noncomm and without
    return dict(tensor_pairs=checks,formal_coefficients=coeffs,
                rejected_diagonal=without,noncommuting=noncomm)
if __name__=='__main__':
    print(json.dumps(dict(words=mixed(),blocks=block()),sort_keys=True))

