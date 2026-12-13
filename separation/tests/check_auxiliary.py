"""Deterministic checks of balanced auxiliary blocks and exceptional modes."""
from cmath import exp
from math import pi
import json

def regular(p,q,k,r):
    n=q*k+r
    A=[[int(i<q*k and j<q*k and (j//k-i//k)%q<p) for j in range(n)] for i in range(n)]
    for s in range(r):
        v=q*k+s
        for l in range(p):
            for i in range(k):
                x,y=l*k+i,l*k+(i+s)%k
                assert A[x][y] and not A[x][v] and not A[v][y]
                A[x][y], A[x][v], A[v][y]=0,1,1
    deg=p*k
    assert all(sum(row)==deg for row in A)
    assert all(sum(col)==deg for col in zip(*A))

def modes(n):
    n1=0
    for t in range(n):
        if (4*t)%n==0:
            continue
        for offsets in (range(n),range(0,n,4),[i for i in range(n) if i%4]):
            assert abs(sum(exp(2j*pi*t*i/n) for i in offsets))<1e-9
            n1+=1
    return n1

if __name__=='__main__':
    count=0
    for q in range(2,9):
        for p in range(1,q):
            for r in range(q):
                for k in range(max(r,1),max(r,1)+4):
                    regular(p,q,k,r)
                    count+=1
    freqs=sum(modes(n) for n in range(4,161,4))
    print(json.dumps({'balanced_blocks':count,'nonexceptional_fourier_sums':freqs},sort_keys=True))
