"""Independent checks for the adaptive value lower bound.

Run python -B check_energy.py. Requires Python 3.11+ and its standard library.
Interpolation and the stopped experiments use fractions. Large constants are
checked in logarithmic coordinates. The complex circle check is numerical.
Finite trees below use toy parameters to exercise the proof identities.
"""
from cmath import exp as cexp
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as F
from itertools import product
from math import exp, factorial, pi, prod
import json


def check_prior():
    num_nodes = moments = tails = 0
    for m, M, C in [(1, 3, 64), (2, 5, 128), (3, 6, 256), (4, 7, 1024)]:
        d = 8*m
        inner = [-8-F(8*h, d-1) for h in range(d)]
        outer = [F(sign*C*j, m) for j in range(m+1, m+M+1)
                 for sign in (1, -1)]
        nodes = inner + outer
        num_nodes += len(nodes)
        weights = {t: prod(v/(v-t) for v in nodes if v != t) for t in nodes}
        Z = sum(l for l in weights.values() if l > 0)
        assert Z == 1 + sum(-l for l in weights.values() if l < 0)
        weak = {t: l/Z for t, l in weights.items() if l > 0}
        strong = {t: -l/Z for t, l in weights.items() if l < 0}
        strong[F(0)] = 1/Z
        assert all(t <= -8 or t > 16 for t in weak)
        for j in range(len(nodes)):
            assert sum(p*t**j for t,p in weak.items()) == sum(
                p*t**j for t,p in strong.items())
            moments += 1
        # The coefficient at the next degree cannot cancel.
        assert sum(l*t**len(nodes) for t,l in weights.items()) != 0
        N = m + M
        for t in outer:
            j = int(abs(t)*m/C)
            base = F(factorial(N)**2, factorial(N-j)*factorial(N+j))
            deleted = prod(F(j*j-h*h, h*h) for h in range(1, m+1))
            assert abs(weights[t]) == base*deleted*abs(prod(v/(v-t) for v in inner))
            assert abs(weights[t]) <= F(3*j,m)**(2*m)*F(32*m,C*j)**d
        for t in inner:
            assert prod(v/(v-t) for v in outer) == prod(
                1/(1-(t*m/(C*j))**2) for j in range(m+1,N+1))
        for law in (weak,strong):
            actual = sum(l*t**12 for t,l in law.items() if abs(t)>16)
            upper = 2*C**12 * 3**(2*m) * F(32,C)**d * sum(
                F(m,j)**(6*m-12) for j in range(m+1,N+1))
            assert 0 < actual <= upper
            tails += 1
        # A hard indicator inserted in every hybrid can destroy even the
        # degree-zero match. This cutoff leaves only the point at zero.
        assert sum(p for t,p in weak.items() if t*t<=1)==0
        assert sum(p for t,p in strong.items() if t*t<=1)>0
        assert sum(p*max(t+8,0)**2 for t,p in weak.items()) <= 4*sum(
            p*t**12 for t,p in weak.items() if t>16)
    return dict(grids=4, nodes=num_nodes, exact_moments=moments, tail_checks=tails)


def check_constants():
    # C = exp(800) exceeds ordinary double precision. These inequalities
    # compare logs at the lower endpoint and on both sides of floor jumps.
    with localcontext() as ctx:
        ctx.prec = 60
        coefficient = 8*(800-Dec(32).ln())-2
        assert coefficient > 6*1001
        assert 8*(4*Dec(1).exp()).ln()+1 < 21
        assert 194-Dec(10**6)/256 <= -Dec(10**6)/512
        assert (Dec(2)/3-2*Dec('0.05'))*2 > 1+Dec('0.03')+2*Dec('0.01')
        assert (Dec(1)/4)*Dec(2).ln() > Dec(1)/16
        samples = ['1000000','1000999.99999999','1001000','1001000.00000001',
                   '5723456.125','999999999.9','1e12','1e30']
        for v in samples:
            D = Dec(v)
            m = D//1000
            assert D/1001 <= m <= D/1000
            assert coefficient*m >= 6*D
            assert m/(6*m-13) <= 1
            assert (8*m).ln()+21*m+Dec(2).ln() < D/10
            assert Dec(2).ln()+12*800-6*D < -4*D
            # x = exp(D)-2 >= exp(D)/2 in this range.
            assert (2*10**6*D).ln()-D <= -D/10
            # The KL contribution to P(E) is bounded by 512*8*x^-3.
            assert Dec(8*512*8*200).ln() < 3*D
        return dict(log_scale_cases=len(samples), weight_decay_at_least=6)


N = 3
R = F(1,8)
THETA = F(1,4)
LAM = 2048 * R*R * THETA


def next_cell(logbook):
    """A single deterministic history-dependent rule with a six-read cap."""
    if len(logbook) == 6 or (len(logbook)==4 and logbook[-1][2]==1):
        return None
    if not logbook:
        return 0,0
    if len(logbook)==1:
        return (1 if logbook[0][2]>0 else 2),0
    idx = sum((k+1)*(2+x) for k,(_,_,x) in enumerate(logbook))
    cells = [c for c in product(range(N),repeat=2)
             if all(c!=(a,j) for a,j,_ in logbook)]
    return cells[idx%len(cells)]


def leaves(t=()):
    cell = next_cell(t)
    if cell is None:
        yield t
    else:
        for x in (-1,1):
            yield from leaves(t+((*cell,x),))


def stop(t, b, limit, omit=None):
    charge = F(0)
    for k,(a,_,_) in enumerate(t,1):
        if a != omit:
            charge += b[a]**2
        if charge > limit:
            return t[:k]
    return t


def law(t,b):
    # Enumerate the full hidden mark vector. Only answers requested along
    # this transcript enter the probability.
    total = F(0)
    for marks in product((0,1), repeat=N):
        mass = THETA**sum(marks)*(1-THETA)**(N-sum(marks))
        for a,j,x in t:
            mass *= (1+x*b[a]*(marks[j]-THETA)/(1-THETA))/2
        total += mass
    return total


def posterior(t,b,j,i):
    odds = THETA/(1-THETA)
    for a,col,x in t:
        if col==j and a!=i:
            odds *= (1+b[a]*x)/(1-b[a]*x*THETA/(1-THETA))
    return odds/(1+odds)


def coefficients(t,b,i,online=False):
    # The deliberate negative control "online" discards subsequent reads.
    def entry(k,j):
        u = posterior(t[:k] if online else t,b,j,i)
        return (u-THETA)/(1-THETA)
    return tuple(x*entry(k,j) for k,(a,j,x) in enumerate(t) if a==i)


def soft(z,J):
    return cexp(-z)*sum(z**k/factorial(k) for k in range(J+1))


def check_trees():
    paths = list(leaves())
    param = (F(-1,16),F(-1,32),F(1,16))
    exact = crossings = wrong = changed = circles = 0
    for limit in (F(1,512),F(1,128),F(3,256)):
        for t in paths:
            stops = [stop(t,param,limit,i) for i in range(N)]
            counts = [sum(a==i for a,_,_ in v) for i,v in enumerate(stops)]
            assert sum(counts) <= len(t)
            if sum(param[a]**2 for a,_,_ in t)>limit:
                assert sum(c*x*x for c,x in zip(counts,param))>limit
                crossings += 1
        for i in range(N):
            def modify(v):
                return tuple(v if a==i else x for a,x in enumerate(param))
            base = modify(F(0))
            transcripts = {stop(t,base,limit,i) for t in paths}
            reference = {t:law(t,base) for t in transcripts}
            assert sum(reference.values())==1
            for v in (-R, param[i], R):
                b = modify(v)
                assert {stop(t,b,limit,i) for t in paths} == transcripts
                changed += int({stop(t,b,limit) for t in paths} !=
                               {stop(t,base,limit) for t in paths})
                total = F(0)
                supermean = compensated = 0.0
                for t,prob0 in reference.items():
                    a = coefficients(t,b,i)
                    ratio = prod(1+v*c for c in a)
                    actual = law(t,b)
                    assert prob0*ratio == actual
                    w = [posterior(t,b,j,None) for j in range(N)]
                    V = prod(1+(v0-THETA)**2/(v0+THETA) for v0 in w)
                    H = sum(b[row]**2 for row,_,_ in t)
                    supermean += float(actual*V)*exp(float(-16*THETA*H))
                    if abs(v)==R:
                        A = sum(((posterior(t,b,j,i)-THETA)/(1-THETA))**2
                                for j in range(N))
                        compensated += float(actual)*exp(float(2*R**2*A-LAM*H/2))
                    total += actual
                    wrong += int(prod(1+v*c for c in coefficients(t,b,i,True))!=ratio)
                    exact += 1
                assert total==1
                assert supermean <= 1+1e-12
                assert compensated <= exp(float(64*R**4*N*THETA**2))+1e-12
            for t in transcripts:
                a = coefficients(t,base,i)
                A = sum(c*c for c in a)
                endpoints = sum(prod(1+v*c for c in a) for v in (-R,R))
                other = sum(base[row]**2 for row,_,_ in t)
                hr = other+len(a)*R**2
                for j in range(12):
                    z = float(R)*cexp(2j*pi*j/12)
                    factor = prod(1+z*float(c) for c in a)
                    assert abs(factor) <= float(endpoints)*exp(float(2*R*R*A))+1e-12
                    for J in (0,1,3):
                        gz = soft(float(LAM)*(float(other)+len(a)*z*z),J)
                        bound = 2**J*exp(float(-LAM*hr/2+2*LAM*N*R**2))
                        assert abs(gz) <= bound*(1+1e-12)
                        circles += 1
    assert min(wrong,changed,crossings)>0
    return dict(full_paths=len(paths), exact_ratios=exact, charged_crossings=crossings,
                hard_stop_support_changes=changed, wrong_online_ratios=wrong,
                complex_circle_points=circles)


def check_cutoff():
    points = 0
    for J in (1,2,4,8,16,32,64):
        for x in (0, .125, 1, 3, 8, 32, 64):
            for y in (0,.25,1,4,12,28):
                for j in range(24):
                    v = x+y*cexp(2j*pi*j/24)
                    assert abs(soft(v,J)) <= 2**J*exp(-(x+y)/2+2*y)*(1+1e-11)
                    points += 1
        for x in (0,J/8,J/4):
            assert 1-2**(-J)*exp(x)-1e-12 <= soft(x,J).real <= 1+1e-12
    # z = ir and H_-i=0 give a negative real argument. Suppressing the
    # endpoint correction term in the complex estimate is unsound.
    assert abs(soft(-4,1)) > 2*exp(-2)
    assert abs(soft(4,1)) < abs(soft(-4,1))
    return dict(cutoff_points=points, missing_complex_correction_rejected=True)


def main():
    return dict(prior=check_prior(), constants=check_constants(),
                stopped=check_trees(), poisson=check_cutoff())


if __name__=='__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
