"""Exhaustive, exact small-game tests for the rank-one two-batch protocol.

Payoffs are integers divided by 16; one integer unit is delta. Hidden real
rank-one matrices can contain negative entries. Ties test all allowed choices.
"""
from itertools import product


def check():
    boards = branches = 0
    largest = 0
    for weights in product(range(-1, 4), repeat=4):
        hidden = [weights[i] * weights[2 + j] for i in range(2) for j in range(2)]
        for noise in product((-1, 0, 1), repeat=4):
            data = [b + d for b, d in zip(hidden, noise)]
            if min(data) < 0 or max(data) > 16:
                continue
            boards += 1
            for o in range(2):
                for a in range(2):
                    maximum = data[2*a + o]
                    if maximum != max(data[o::2]):
                        continue
                    for j in range(2):
                        minimum = data[2*a + j]
                        if minimum != min(data[2*a:2*a+2]):
                            continue
                        c = o if maximum - minimum <= 4 else j
                        upper = maximum if c == o else minimum + 4
                        gap = max(data[c::2]) - minimum
                        assert 0 <= gap <= upper - minimum <= 4
                        branches += 1
                        largest = max(largest, gap)
    print(f"{boards} rational input/witness pairs; {branches} admissible choices; maximum gap {largest}/16")


if __name__ == "__main__":
    check()
