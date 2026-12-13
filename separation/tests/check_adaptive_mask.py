# Exact tests for degree-4 noise coefficients under an adaptive mask.
"""Local Gaussian moment identities for the matrix power-series update.

Every increment is tested against a symmetric three-point law whose first five
moments match N(0,1/3). This gives exact fourth-degree one-step checks. The
dynamic program optimizes a discrete toy law and is not an exact Gaussian
adaptive experiment. It does not check Gaussian concentration or limits.
"""
from itertools import product
from functools import lru_cache
import json
from fractions import Fraction
edges = tuple(product(range(2), range(2,5)))
# State 2 denotes not yet read. -1,0,1 denote revealed noise values.
dist = ((-1,1),(0,4),(1,1))
size=5
def nxt(state,k,x):
    return state[:k]+(x,)+state[k+1:]
def proj(a,q):
    return sum(a[i][j]*x*y for i,x in enumerate(q) if x for j,y in enumerate(q) if y)
def raw(state):
    return tuple(k for k,v in enumerate(state) if v==2)
def cells():
    return product(range(size),repeat=2)
@lru_cache(None)
def coefficients(state):
    # a[r] = 3^floor(r/2) P_r.
    nb=[[] for _ in range(size)]
    for (i,j),x in zip(edges,state):
        if x!=2:
            nb[i].append((j,x));nb[j].append((i,x))
    def mul(z):return tuple(tuple(sum(x*z[v][j] for v,x in nb[i]) for j in range(size)) for i in range(size))
    I=tuple(tuple(int(i==j) for j in range(size)) for i in range(size))
    a=[I,mul(I)]
    for r in range(2,5):
        m=mul(a[-1])
        a.append(tuple(tuple((1 if r&1 else 3)*m[i][j]-len(nb[i])*a[r-2][i][j]
                     for j in range(size)) for i in range(size)))
    return a
checked=nonzero=negative=miss_squared=miss_drift=0
for state in product((-1,0,1,2),repeat=len(edges)):
    a=coefficients(state)
    for k in raw(state):
        i,j=edges[k];flip={i:j,j:i}
        children=[(coefficients(nxt(state,k,x)),w) for x,w in dist]
        for r in range(1,5):
            for t,u in cells():
                observed=sum(w*b[r][t][u] for b,w in children)-6*a[r][t][u]
                expected=0
                if r==4 and t in flip and u in flip:
                    main=6*a[2][flip[t]][flip[u]]
                    remainder=6*(t==u)
                    expected=main+remainder
                    miss_drift+=observed!=remainder
                    miss_squared+=observed!=main
                    nonzero+=observed!=0
                    negative+=observed<0
                assert expected==observed
                checked+=1
q=(0,0,1,0,0)  # first of the three column coordinates
@lru_cache(None)
def extrema(s):
    a=coefficients(s); choices=[proj(a[4],q)*(6**len(raw(s)))]
    lo,hi=choices[0],choices[0]
    for k in raw(s):
        cs=[(extrema(nxt(s,k,x)),w) for x,w in dist]
        lo=min(lo,sum(e[0]*w for e,w in cs))
        hi=max(hi,sum(e[1]*w for e,w in cs))
    return lo,hi
vals = [str(Fraction(v,9*6**len(edges))) for v in extrema((2,)*len(edges))]
assert checked==614400 and nonzero==9984 and negative==384
assert miss_drift==10368 and miss_squared==12288
assert vals==['-8/81','26/81']
print(json.dumps(dict(states=coefficients.cache_info().currsize,checks=checked,nonzero=nonzero,
      negative=negative,omit_delta_EP2E=miss_drift,omit_delta_squared_E_squared=miss_squared,
      adaptive_signed_mean=vals)))
