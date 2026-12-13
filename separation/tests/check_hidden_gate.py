"""Finite checks of the label-removal algebra. Python 3, standard library.
These checks do not prove the matrix concentration or asymptotic claims.
"""
import json
from fractions import Fraction as F
from itertools import product
from math import prod


def gate(a,c):
    return a*(c-8)/65


def check():
    lam=F(1,32)
    z=(F(1,2),-F(1,3),F(1,5))
    w=(F(2,3),-F(4,7),F(5,9))
    n=bad_diag=bad_share=0
    for row,amp in product((8,0,-5),(-6,-2,2,6)):
        target=F(row==-5)
        means=[lam*row,lam*row]+[lam*(row+amp*v) for v in w]
        weight=main=diag=shared=0
        for x in product((-1,1),repeat=5):
            prob=prod((1+b*t)/2 for b,t in zip(x,means))
            g=gate(F(x[0],1)/lam,F(x[1],1)/lam)
            gh=gate(F(x[0],1)/lam,F(x[0],1)/lam)
            y=[v+5*lam for v in x[2:]]
            dot=sum(a*b for a,b in zip(y,z))
            stat=dot**2-sum(a*a*b*b for a,b in zip(y,z))
            weight+=prob*g
            main+=prob*g*stat
            diag+=prob*g*dot**2
            shared+=prob*gh
        expected=target*(lam*amp)**2*(
            sum(a*b for a,b in zip(w,z))**2
            -sum(a*a*b*b for a,b in zip(w,z)))
        assert weight==target
        assert main==expected
        bad_diag+=diag!=expected
        bad_share+=shared!=target
        n+=1
    assert bad_share==n and bad_diag==4
    assert (F(12,13))**200 < F(1,2**20)
    return dict(gate_cases=n,shared_gate_rejected=bad_share,uncorrected_diagonal_rejected=bad_diag)


if __name__=="__main__":
    print(json.dumps(check(),sort_keys=True))
