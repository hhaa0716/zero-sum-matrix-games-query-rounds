"""Finite checks for the deterministic profile appendix (Python 3.11+, standard library).
No asymptotic or formal-verification claim. Tiny Fourier variance cases use float.
Other cases use rational arithmetic. Each negative control omits an essential step.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod, exp, sqrt
from cmath import exp as cexp
import json

def average(v):
    vals=list(v)
    return sum(vals)/len(vals)

def fourier():
    cases=paths=uncorrected=0
    n=4
    for a,b,c,d in product((-1,1), repeat=4):
        mat=[[a,b,a,b],[c,d,c,d],[a,b,a,b],[c,d,c,d]]
        z=[sum(row)/2 for row in mat]
        for m in (1,2,3):
            for w in (0.25,0.5,1):
                H=exp(w*w*n/(2*m))
                data={J:average(prod(1+1j*w*2*row[j]/m for j in J)
                                for row in mat)
                      for J in product(range(n),repeat=m)}
                paths+=len(data)
                assert max(map(abs,data.values()))<=H+1e-11
                mu=average(data.values())
                target=average(cexp(1j*w*t) for t in z)
                assert abs(mu-average((1+1j*w*t/m)**m for t in z))<1e-11
                K2=sum(v*v for row in mat for v in row)/n
                assert abs(mu-target)<=H*w*w*K2/(2*m)+1e-11
                var=average(abs(u-mu)**2 for u in data.values())
                total=0.
                for k in range(m):
                    groups={}
                    for J,v in data.items():
                        groups.setdefault(J[:k]+J[k+1:],[]).append(v)
                    vs=[average(abs(u-average(v))**2 for u in v) for v in groups.values()]
                    assert max(vs)<=w*w*K2*H*H/(m*m)+1e-11
                    total+=average(vs)
                assert var<=total+1e-11
                plug=average(average(cexp(1j*w*2*sum(row[j] for j in J)/m)
                             for row in mat) for J in data)
                uncorrected+=int(abs(plug-target)>0.01)
                cases+=1
    assert uncorrected>0
    return dict(matrices_and_params=cases, draw_lists=paths, plug_in_bias=uncorrected)

def selection():
    cases=0
    for ps in product((Q(1,4),Q(1,2),Q(3,4)),repeat=4):
        for b in range(4):
            selected=[(x,prod(p if v else 1-p for p,v in zip(ps,x)))
                      for x in product((0,1),repeat=4) if sum(x)<=b]
            for i in range(4):
                assert sum(x[i]*w for x,w in selected)<=ps[i]*sum(w for x,w in selected)
                cases+=1
    return cases

def hinges():
    cases=no_negative=0
    for xs in product(range(-2,3),repeat=4):
        for k in range(1,5):
            revenue=Q(max(sum(xs[i] for i in S) for S in combinations(range(4),k)),k)
            scores=[t+Q(sum(max(x-t,0) for x in xs),k) for t in range(-2,3)]
            assert revenue==min(scores)
            no_negative+=int(revenue!=min(scores[2:]))
            cases+=1
    assert no_negative>0
    return dict(exact=cases, wrong_nonnegative_threshold=no_negative)

def binary():
    def frame(A,d,pad):
        m=len(A); n=2*d*m+pad
        def entry(i,j):
            i%=2*d*m
            j%=2*d*m
            r=i%m
            c=j%m
            if i//(2*m)==j//(2*m):return A[r][c]
            return int(((r&c).bit_count() + i//m + j//m)%2==0)
        return [[entry(i,j) for j in range(n)] for i in range(n)]
    def payrow(A,y):return [sum(p for p,e in zip(y,row) if e) for row in A]
    games=tests=responses=0
    for m in (2,3,4,5):
        for d in (2,3,4):
            for pad in (0,1,2*d-1):
                for L in range(m+1):
                    A=[[int((i-j)%m<L) for j in range(m)] for i in range(m)]
                    G=frame(A,d,pad);n=len(G)
                    y=[Q(1,2*d*m)]*(2*d*m)+[Q(0)]*pad
                    expected=Q(1,2)+(Q(L,m)-Q(1,2))/d
                    assert set(payrow(G,y))==set(payrow(list(zip(*G)),y))=={expected}
                    assert max(y)<=Q(1,n//2)
                    games+=1
    for bits in product((0,1), repeat=4):
        A=[bits[:2],bits[2:]]
        for d in (2,3,4):
            for pad in (0,1,2*d-1):
                G=frame(A,d,pad)
                for q in (-1,0,1):
                    J=[j for j in range(2) if sum(A[i][j] for i in range(2))-1<=q]
                    chosen=[j for j in range(4*d) if (sum(G[i][j] for i in range(4*d))-2*d)<=q*2]
                    assert chosen==[j for j in range(4*d) if j%2 in J]
                    tests+=1
                    if not J:continue
                    for i in range(len(G)):
                        v=Q(sum(G[i][j] for j in chosen),len(chosen))
                        u=Q(sum(A[i%2][j] for j in J),len(J))
                        assert v==Q(1,2)+(u-Q(1,2))/d
                        responses+=1
    assert Q(1,96)-(1-exp(-1))/24 < -Q(1,64)
    assert Q(5000)-Q(10**6,128)<=-Q(10**6,400)
    assert 2*(Q(1,6)-Q(4,1000))**2>Q(4,100)
    assert (4-2*Q(1,6))*Q(3,10)>1
    assert 2*Q(1,6)*Q(31,100)+Q(1,100)<Q(1,8)
    return dict(circulant_games=games, covered_profiles=tests, row_responses=responses)

if __name__=='__main__':
    print(json.dumps(dict(fourier=fourier(),hinges=hinges(),selection=selection(),
                          binary=binary()),indent=2,sort_keys=True))
