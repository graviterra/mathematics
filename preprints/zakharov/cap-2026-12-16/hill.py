hill = (
    0,
    8,
    11,
    15,
    18,
    26,
    27,
    35,
    37,
    41,
    45,
    50,
    60,
    66,
    80,
    81,
    88,
    90,
    95,
    100,
    102,
    110,
    120,
    129,
    137,
    142,
    147,
    152,
    153,
    157,
    170,
    178,
    185,
    189,
    196,
    200,
    201,
    212,
    214,
    218,
    219,
    229,
    233,
    237,
    242,
)
from itertools import product

V = list(product(range(3), repeat=5))


def third(a, b):
    return tuple((-x - y) % 3 for x, y in zip(a, b))


def sub(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


def rank(D):
    R = []
    for d in D:
        for i, v in R:
            if d[i]:
                d = tuple((x - d[i] * y) % 3 for x, y in zip(d, v))
        if any(d):
            j = next(i for i, a in enumerate(d) if a)
            R.append((j, tuple((a * d[j]) % 3 for a in d)))
    return len(R)


H = [V[i] for i in hill]
F = [d for d in V if any(d) and d[next(i for i, x in enumerate(d) if x)] == 1]
