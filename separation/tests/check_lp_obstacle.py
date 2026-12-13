"""Small exact checks for the linear-objective obstruction.
Finite examples diagnose signs and degree cutoffs. They do not verify the
asymptotic comparison inequality, polynomial approximation or LP duality.
Python >= 3.10. No third-party packages are needed.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import json

D, k, rho = 5, 4, Q(3, 4)
delta = (1 - rho) / 2
R = list(product((-1, 1), repeat=D))
U = [u for u in R if prod(u) == 1]
sets = [s for d in range(k//2+1) for s in combinations(range(D), d)]


def require(pred):
    if not pred:
        raise AssertionError("failed an exact identity")


def chi(x, s):
    return prod(x[i] for i in s)


def mean(cube, f):
    return Q(sum(f(x) for x in cube), len(cube))


K = {(u, r): sum(rho**len(s)*chi(u, s)*chi(r, s) for s in sets)/(len(U)*len(R))
     for u in U for r in R}
negative = sum(x < 0 for x in K.values())
require(negative > 0)
for s in sets:
    for t in sets:
        require(mean(U, lambda u: chi(u, s)*chi(u, t)) == int(t == s))
# A polynomial one degree beyond the safe cutoff need not have equal L2 norms.
bad = lambda x: (chi(x, (0, 1)) + chi(x, (2, 3, 4)))**2
require(mean(U, bad) == 4 and mean(R, bad) == 2)

for u in U:
    require(sum(K[u,r] for r in R) == Q(1, len(U)))
    for i in range(D):
        require(sum(K[u,r] for r in R if r[i] != u[i]) == delta / len(U))
for r in R:
    require(sum(K[u,r] for u in U) == Q(1, len(R)))
    for i in range(D):
        require(sum(K[u,r] for u in U if r[i] != u[i]) == delta / len(R))


def objective(a, w):
    return sum(x*y for x,y in zip(a, w))


def best(w):
    # A simplex whose vertices are the even-parity signs.
    return max(U, key=lambda a: objective(a,w))


def value(w):
    return objective(best(w),w)


gap = mean(U, value)-mean(R, value)
require(gap == 1)
for X, Y in ((U, R), (R, U)):
    cost = sum(K[(x,y) if X is U else (y,x)]*(value(y)-objective(best(x),y))
               for x in X for y in Y)
    require(cost == mean(Y, value) - rho*mean(X, value))

# Test the game comparison identity on a mixed 2-by-2 game.
def mat(w):
    return ((6 + w[0] + w[4], -5 + w[1]), (-4 + w[2], 7 + w[3]))


def eq(w):
    (a,b),(c,d) = mat(w)
    det = a-b-c+d
    return ((Q(d-c,det), Q(a-b,det)), (Q(d-b,det), Q(a-c,det)), Q(a*d-b*c,det))


def pay(x, m, y):
    return sum(x[i]*m[i][j]*y[j] for i,j in product(range(2),repeat=2))


for u,r in K:
    x,_,vu = eq(u)
    _,y,vr = eq(r)
    a = vr-pay(x,mat(r),y)
    b = pay(x,mat(u),y)-vu
    h = sum((r[l]-u[l])*x[i]*y[j] for l,(i,j) in
            enumerate(((0,0),(0,1),(1,0),(1,1),(0,0))))
    require(a >= 0 and b >= 0 and a+b+h == vr-vu)

# Check the L4 contraction and the disk map on rational grids.
# a may be taken real by a common phase rotation. z = (p+iq)/10.
checks = 0
for p,q in product(range(-10,11),repeat=2):
    r2 = p*p+q*q
    if r2+20*abs(q) > 100:
        continue
    require(400*r2 <= (100+p*p-q*q)**2+4*p*p*q*q)
    for a,h,j in product(range(4),range(-3,4),range(-3,4)):
        b2 = h*h+j*j
        left = (100*a*a+r2*b2)**2+400*a*a*(p*h-q*j)**2
        right = 10000*((a*a+b2)**2+4*a*a*h*h)
        require(left <= right)
        checks += 1

print(json.dumps(dict(kernel_pairs=len(K), negative_atoms=negative,
                      matched_products=len(sets)**2, lens_tests=checks,
                      support_gap=int(gap), parity_negative_control=[4,2]),
                 sort_keys=True))
