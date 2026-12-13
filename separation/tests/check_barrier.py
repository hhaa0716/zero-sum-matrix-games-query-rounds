"""Finite checks of the deterministic parts of the orthogonal-correction note."""
from itertools import product

count = 0
for T in (2, 4, 8):
    W = [[(-1) ** ((i & j).bit_count()) for j in range(T)] for i in range(T)]
    for signs in product((-1, 1), repeat=T):
        # a = W^t q, so that the actual correction column is a / T.
        a = [sum(w * z for w, z in zip(row, signs)) for row in W]
        assert sum(x*x for x in a) == T*T
        c = sum(a) // T
        assert c*T == sum(a)
        b = [x-c for x in a]
        energy = sum(x*x for x in b)
        assert energy <= T*T
        # Exact numerator of the second moment of a paired coordinate difference.
        assert sum((x-y)**2 for x in a for y in a) == 2*T*energy
        count += 1

pairs = 0
for m, T in ((3, 2), (3, 3), (2, 4)):
    n = m*T
    def encode(t):
        # Each A_i selects the ith block of coordinates.
        # The masses have common denominator 2TN. The cap slack is (T-1)/(2T).
        s = [int(j == k) for j in t for k in range(T)]
        y = [2*T-1+T*v for v in s]
        assert sum(y) == 2*T*n and max(y) == 2*T+(T-1)
        return s, y
    states = [encode(t) for t in product(range(T), repeat=m)]
    large = 0
    for (s, y), (r, u) in product(states, repeat=2):
        z = [a-b for a, b in zip(s, r)]
        H = sum(a > 0 for a in z)
        large += 4*H >= m
        value = sum(v*(a-b) for v, a, b in zip(z, y, u))
        assert value == 2*T*H
        assert value <= 4*(T-1)*n*max(map(abs, z))
        pairs += 1
    assert 3*large >= len(states)**2
print(f"Verified {count} Walsh columns and {pairs} representation pairs.")

