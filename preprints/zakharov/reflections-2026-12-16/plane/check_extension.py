"""Check the lattice test and complete (p-1)-fold sumsets for small primes."""
from collections import Counter

from check_affine import sites, templates


def rank(template):
    # The shifted colors 1,2,3 have parity vectors (1,1),(0,1),(1,0).
    # This is an invertible permutation of the nonzero elements of F2^2.
    (a, b), (c, d), (e, f) = template
    relations = {a ^ b, c ^ d, e ^ f, a ^ c ^ e}
    return min(2, len(relations - {0}))


def parity_span(pts):
    """Compute the full five-dimensional parity span from the 42 actual points."""
    def encode(q):
        return sum((a % 2) << i for i, a in enumerate(q[1:]))
    origin = encode(pts[0])
    span = {0}
    for q in pts[1:]:
        v = encode(q) ^ origin
        span = span.union(x ^ v for x in span)
    return len(span)


def check_grid(pts, p):
    """Modular sumsets via cyclic shifts of a base-p bit array."""
    full = (1 << (p**5)) - 1
    masks = {}
    for j in range(5):
        stride = p**j
        for k in range(p):
            part = (1 << ((p-k)*stride)) - 1
            lo = part * (full // ((1 << (p*stride)) - 1))
            masks[j, k] = (lo, full ^ lo, k*stride, (p-k)*stride)
    steps = [[masks[j, x % p] for j, x in enumerate(q[1:]) if x % p] for q in pts]
    board = 1
    for i in range(p - 1):
        nxt = 0
        for step in steps:
            block = board
            for lo, hi, rise, fall in step:
                block = ((block & lo) << rise) | ((block & hi) >> fall)
            nxt |= block
        board = nxt
        if i == 0:
            assert board == sum(1 << sum((u % p)*p**j for j, u in enumerate(q[1:]))
                                for q in pts)
    assert board == full


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = Counter()
    for template in templates():
        pts = sites(template)
        k = rank(template)
        assert parity_span(pts) == 2**(k+2)
        counts[k] += 1
    assert counts == {0: 3, 1: 18, 2: 33}
    print("Pure transverse parity rank 0,1,2:", *(counts[i] for i in range(3)))
    for p in (5, 7, 11, 13):
        for q in templates():
            check_grid(sites(q), p)
        print(f"p={p}: every one of 54 templates covers all {p**5} targets in p-1 choices")

