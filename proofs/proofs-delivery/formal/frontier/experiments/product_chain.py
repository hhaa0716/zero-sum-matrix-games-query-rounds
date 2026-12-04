"""Finite exact checks for the signed path of nested hidden-column gadgets.

Payoffs are stored as integers h*D, with A=(1+D)/2. The simulator
discloses one row slot and one base-m digit per batch. Its address choices
use only earlier answers. The kernel proofs provide the general bounds.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def prefix(column, word, j, m, L):
    return column // m**(L-j) == word // m**(L-j)


class Board:
    def __init__(self, h, L, m, slots, digits):
        self.h, self.L, self.m = h, L, m
        self.M = m**L
        self.R = h*L
        self.n = (self.R+1)*self.M
        self.slots, self.digits = slots, digits
        self.words = [sum(digits[p*L+j]*m**(L-1-j) for j in range(L)) for p in range(h)]

    def role_pay(self, role, column, bit):
        h, L, M = self.h, self.L, self.M
        sector, c = divmod(column, M)
        p, j = divmod(role, L)
        val = int(role == 0)
        if j == 0:
            if p < h and sector == p and prefix(c, self.words[p], 1, self.m, L):
                val -= h
            if p > 0 and sector == p-1 and c == self.words[p-1] and (p < h or bit):
                val += h
        elif sector == p and prefix(c, self.words[p], j, self.m, L) and not prefix(c, self.words[p], j+1, self.m, L):
            val += h
        return val

    def get(self, row, column, bit, t=None):
        role, slot = divmod(row, self.M)
        if slot != self.slots[role] or (t is not None and role > t):
            return 0
        return self.role_pay(role, column, bit)

    def value_certificates(self):
        h, L, R = self.h, self.L, self.R
        P = R+1
        # Weights on columns are integer multiples of 1/(hP).
        weights = Counter()
        for p, word in enumerate(self.words):
            for j in range(1, L):
                representative = next(c for c in range(self.M)
                                      if prefix(c, word, j, self.m, L) and not prefix(c, word, j+1, self.m, L))
                weights[p*self.M+representative] = 1
            weights[p*self.M+word] = 1+(h-1-p)*L
        weights[h*self.M] = h*P-sum(weights.values())
        assert min(weights.values()) >= 0 and sum(weights.values()) == h*P
        # Strong uniform marked-row strategy guarantees 1/(hP) signed.
        assert min(sum(self.role_pay(i, c, True) for i in range(P)) for c in range(self.n)) == 1
        # This explicit column distribution proves the matching upper bound.
        assert max(sum(count*self.role_pay(i, c, True) for c,count in weights.items()) for i in range(P)) == h
        # On the weak board, the last row guarantees signed zero; the uniform
        # mixture of terminals holds every row to zero. On the strong board
        # only the last hidden row gains, by 1/h signed against this mixture.
        assert all(self.role_pay(R, c, False) == 0 for c in range(self.n))
        for bit in (False,True):
            for i in range(P):
                z = sum(self.role_pay(i, p*self.M+word, bit) for p,word in enumerate(self.words))
                assert z == (h if bit and i == R else 0)
        return F(1,2), F(1,2)+F(1,2*h*P)


def exhaustive_prebatch(h, L, m):
    R, M = h*L, m**L
    populations = [Counter() for _ in range(R)]
    misses = [Counter() for _ in range(R)]
    N_worlds = 0
    for digits in product(range(m), repeat=R):
        # The payoff of a marked role is unaffected by its actual slot.
        zero = Board(h,L,m,(0,)*(R+1),digits)
        old, new = zero.value_certificates()
        assert new-old == F(1,2*h*(h*L+1))
        # Only future roles can cause discrepancies. Weak support is a
        # subset of strong support for this masked simulator.
        support = [[c for c in range(h*M) if zero.role_pay(role,c,True)]
                   for role in range(R+1)]
        for slots in product(range(M), repeat=R+1):
            N_worlds += 1
            for t in range(R):
                history = (tuple(slots[:t]),tuple(digits[:t]))
                populations[t][history] += 1
                for role in range(t+1, R+1):
                    for col in support[role]:
                        misses[t][(history, role*M+slots[role], col)] += 1
    extremal = []
    for t in range(R):
        worst = max(F(count,populations[t][history]) for (history,_,_), count in misses[t].items())
        assert worst <= F(1,M*m)
        extremal.append(str(worst))
    # No terminal row slot is disclosed by time R; a fixed output strategy
    # gives expected mass at most 1/M to its uniformly hidden final slot.
    print(f"h={h}, L={L}, m={m}: {N_worlds} worlds; bit-independent simulation; "
          f"max conditional collision by batch {extremal}; value {old} vs {new}")


def capped_run(board, bit, B, sim):
    cost, trace, choices = 0, [], []
    for t in range(board.R):
        history_hash = sum((j+3)*(v+2*board.h) for j,v in enumerate(trace))
        # Aim at the first unrevealed row's own sector or its preceding
        # terminal sector. Alternate repeated requests and distinct cells.
        role = t+1
        p,j = divmod(role,board.L)
        sector = p if j else p-1
        addr = (role*board.M+(history_hash%board.M),
                sector*board.M+(history_hash//3)%board.M)
        names = [addr,addr] if t%3 == 0 else [addr]
        if cost+len(names)>B:
            break
        cost += len(names)
        choices.extend((t,row,col) for row,col in names)
        trace.extend(board.get(row,col, bit, t if sim else None) for row,col in names)
    return tuple(trace),choices,cost


def adaptive_check(B):
    h,L,m = 2,2,2
    R,M = h*L,m**L
    union=Counter()
    total=0
    terminal_hits=0
    for slots in product(range(M),repeat=R+1):
        for ds in product(range(m),repeat=R):
            total += 1
            b=Board(h,L,m,slots,ds)
            sim,cells,paid=capped_run(b,False,B,True)
            assert paid<=B
            guess = sum((j+13)*(v+2*h) for j,v in enumerate(sim)) % M
            terminal_hits += int(guess==slots[-1])
            for bit in (False, True):
                real,_,cost = capped_run(b,bit,B,False)
                bad = any(b.get(i,j,bit)!=b.get(i,j,False,t) for t,i,j in cells)
                assert cost<=B and (real==sim or bad)
                union[bit]+=int(bad)
    risks=[F(union[x],total) for x in (False,True)]
    assert max(risks)<=F(B,M*m)
    assert F(terminal_hits,total) == F(1,M)
    print(f"Fully adaptive toy query rule, whole-batch hard cap {B}, repeated cells billed: "
          f"real-vs-sim bad-trace rates {risks}, upper bound {F(B,M*m)}; "
          f"simulated final-row exact hit {F(terminal_hits,total)}.")


if __name__ == "__main__":
    exhaustive_prebatch(1,3,2)
    exhaustive_prebatch(2,2,2)
    adaptive_check(4)
    adaptive_check(6)
