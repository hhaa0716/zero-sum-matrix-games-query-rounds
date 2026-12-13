"""Exact finite checks for the split-graph simulation, with no external dependencies."""
import itertools as it
from fractions import Fraction as Q
import json

PAIRS = list(it.combinations(range(4), 2))

def graph(B):
    m = len(B)
    k = m + len(PAIRS)
    G = [set(range(k)) for _ in range(k)]
    for i,row in enumerate(B):
        for a in range(4):
            S = {j for j in range(m) if row[j]}
            S.update(m+j for j,p in enumerate(PAIRS) if a in p)
            idx = len(G)
            G.append(S | {idx})
            for j in S:
                G[j].add(idx)
    n = len(G)
    assert G[m] | G[m+5] == set(range(n))
    assert all(i in u and all(i in G[j] for j in u) for i,u in enumerate(G))
    assert all(x&y for x,y in it.combinations(G,2))
    return G

def check():
    nproj = nscalar = ndual = 0
    def certify(G,x,y,d):
        assert sum(x.values()) == sum(y.values()) == 1
        assert all(sum(x.get(j,0) for j in S) >= d for S in G)
        assert all(sum(y.get(j,0) for j in S) <= d for S in G)
        assert all(len(S)<len(G) for S in G)
    for a,b,c,e in it.product(range(2),repeat=4):
        A=[[a,b],[c,e]]
        G=graph(A)
        for p in it.combinations_with_replacement(range(len(G)),4):
            cov=min(sum(j in S for j in p) for S in G)
            y=[j for j in p if j<2]
            t=min(sum(row[j] for j in y) for row in A)
            assert 2*cov<=2*t+4-len(y)
            if cov>2:
                assert len(y)>0 and 4*t>=cov*len(y)
            nproj+=1
        # Exact dual and primal witnesses for every binary 2 x 2 matrix.
        choices=[(Q(i,2),1-Q(i,2)) for i in range(3)]
        v,y=min((max(sum(z*h for z,h in zip(row,mix)) for row in A),mix) for mix in choices)
        val,x=max((min(sum(z*h for z,h in zip(row,mix)) for row in zip(*A)),mix) for mix in choices)
        assert v==val
        for K in (4,6,8):
            h = Q(1,2)-Q(1,K)
            def entry(i,j):
                r=(j//2 - i//2)%K
                if not r:return 0
                if r<K//2:return 1-A[i%2][j%2]
                return 1
            B=[[entry(i,j) for j in range(2*K)] for i in range(2*K)]
            d=1-Q(1,K)-h*v
            idx=2*K+6
            certify(graph(B),{i:y[i%2]/K for i in range(2*K)},
                    {idx+i:x[(i//4)%2]/(4*K) for i in range(8*K)},d)
            nscalar+=1
    # Four public classes with two columns each. One hidden forbidden
    # column per class. Public packing neighborhoods stay invariant.
    fixed = None
    for u in it.product(range(2),repeat=4):
        B=[[int(i!=j//2) for j in range(8)] for i in range(4)]
        B+=[[int(j%2!=u[j//2]) for j in range(8)] for i in range(4)]
        G=graph(B)
        x={2*i+1-u[i]:Q(1,4) for i in range(4)}
        y={14+i:Q(1,16) for i in range(16)}
        certify(G,x,y,Q(3,4))
        D=[G[i] for i in y]
        if fixed is None:fixed=D
        assert fixed==D
        ndual+=1
    return dict(projections=nproj,scalar_certificates=nscalar,public_packings=ndual)

if __name__=="__main__":
    print(json.dumps(check(),indent=2))

