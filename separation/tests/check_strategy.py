"""Finite regression checks for the strategy lower bound with the same column rule.
Python >= 3.11, standard library. Small cases use rectangular toy parameters.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, sqrt, log
import json

def check():
    N=4
    rows=[tuple(int(i in T) for i in range(N)) for T in combinations(range(N),N//2)]
    games=col_checks=guards=wrong=0
    for B in product(rows,repeat=2):
        for pad in [0,1,5]:
            n0=128
            n=n0+pad
            D=(n0-4*N)//2
            h=ceil(sqrt(n))
            A=[[0]*n0 for _ in range(n0)]
            for j in range(n0-2):
                row=B[(j//2)%len(B)]
                x=[b^(j%2) for b in row]
                for i in range(2*N):
                    A[i][j]=x[i%N]
                    A[i+2*N][j]=1-x[i%N]
                for g in range(D):
                    if (g-j)%D<h:continue
                    A[4*N+2*g][j]=x[g%N]
                    A[4*N+2*g+1][j]=1-x[g%N]
            for i in range(2*N):A[i][n0-2+i//N]=1
            assert all(sum(row)<=n0//2 for row in A)
            assert all(sum(row)==n0//2 for row in A[:2*N])
            for j in range(n0-2):
                assert sum(2*row[j]-1 for row in A)==-2*h
                col_checks+=1
            for j in [n0-2,n0-1]:
                assert sum(2*row[j]-1 for row in A)<=-2*h
            assert Q(-2*h,n0)<-Q(93,100)/sqrt(n)
            G=[r+r[:pad] for r in A+A[2*N:2*N+pad]]
            assert len(G)==n and all(len(r)==n for r in G)
            assert all(sum(r[:n0])<=n0//2 for r in G)
            for j in range(n):
                assert sum(r[j] for r in G[:2*N])==N
                guards+=1
            # Omitting the edits leaves balanced paired columns, excluded by the rule.
            wrong+=int(-2*h<0)
            games+=1
    projections=failures=0
    for denom in [40,60,100,120]:
        for delta in range(1,denom//10):
            s=Q(delta,denom)
            for removed in range(2*delta+1):
                r=Q(removed,denom)
                for a in range(denom+1):
                    z=Q(a,denom)
                    if min(z,1-z)*(1-r)+r>=Q(1,2)-s:
                        assert abs(z-Q(1,2))<=2*s/(1-2*s)
                        projections+=1
                        failures+=int(abs(z-Q(1,2))>s)
    assert Q(3,32)*Q(2,3)**2/2>Q(1,64)>log(513)/1e5
    assert Q(1,32)-4*Q(8,256)**2>Q(1,64)
    assert Q(2,1)<sqrt(4096)/8
    assert failures>0 and wrong>0
    return dict(games=games,paired_column_sums=col_checks,primary_guarantees=guards,
                projections=projections,reject_omitted_edits=wrong,
                reject_noninflated_projection=failures)

if __name__=='__main__': print(json.dumps(check(),indent=2,sort_keys=True))
