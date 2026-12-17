"""Direct prism sumsets and signed counts for PRISM.md. Python 3.11+."""
from itertools import combinations_with_replacement, product
from math import comb

Triple = tuple[int, int, int]


def height_masks(p: int, h: Triple) -> list[int]:
    """Count reached triples at each step by direct modular translation."""
    u, v, w = h
    points = [(2, 0, 0), (0, 2, 0), (0, 0, 0)]
    for sign in (-1, 1):
        points.extend([(0, 1, sign*u), (1, 0, sign*v), (1, 1, sign*w)])
    # At index p*x + y, bit j means height j is reachable.
    size = p*p
    full = (1 << p) - 1
    state = [1] + [0]*(size - 1)
    counts = []
    steps = [
        (j % p, [p*((x + a) % p) + (y + b) % p
                 for x, y in product(range(p), repeat=2)])
        for a, b, j in points
    ]
    for _ in range(p - 1):
        nxt = [0]*size
        for shift, move in steps:
            for i, mask in enumerate(state):
                nxt[move[i]] |= ((mask << shift) & full) | (mask >> (p-shift))
        state = nxt
        counts.append(sum(s.bit_count() for s in state))
    return counts


def add(p: int, table: list[int], terms: list[Triple]) -> list[int]:
    """Convolve an F_p-valued array with weighted (y, height) points."""
    out = [0]*(p*p)
    for j, val in enumerate(table):
        if val:
            y, w = divmod(j, p)
            for dy, dw, weight in terms:
                i = p*((y+dy) % p) + (w+dw) % p
                out[i] = (out[i]+weight*val) % p
    return out


def check_moments(p: int, h: Triple) -> None:
    """Evaluate signed representation counts without truncated polynomials."""
    u, v, w = h
    a, b, c = u*u, v*v, w*w
    half = pow(2, -1, p)
    low, high = pow(2*v, -1, p), pow(2*w, -1, p)
    # Original uncentered coordinates, with x=0 on D and x=1 otherwise.
    diamond = [(0, 0, 1), (2, 0, 1), (1, u, -1), (1, -u, -1)]
    trapezoid = [(0, v, -low), (0, -v, low), (1, w, high), (1, -w, -high)]
    even = [(0, v, -half), (0, -v, -half), (1, w, half), (1, -w, half)]
    odd = [(1, w, high), (1, -w, -high)]
    for t in range(p):
        r = p-1-t
        k = r//2
        factor = comb(r, k)*pow(-a, k, p) % p
        table = [1] + [0]*(p*p-1)
        for _ in range(r):
            table = add(p, table, diamond)
        for _ in range(t-t%2):
            table = add(p, table, trapezoid)
        if t % 2 == 0:
            assert set(table) == {factor}
        elif p > 3:
            constant = (c-b)*(t+2)*pow(6, -1, p)
            assert add(p, table, even) == [
                factor*(-a*(r+t*half-y)+constant) % p
                for y in range(p) for _ in range(p)
            ]
            assert add(p, table, odd) == [
                -factor*s % p for _ in range(p) for s in range(p)
            ]


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p in (3, 5, 7, 11, 13, 17, 19):
        # Height signs do not affect the sets. Permutations relabel the axes.
        heights = range(1, (p+1)//2)
        holes = []
        for h in combinations_with_replacement(heights, 3):
            counts = height_masks(p, h)
            assert counts[0] == 9 and counts[-1] == p**3
            assert counts[-2] < p**3
            holes.append(p**3-counts[-2])
        print(f"p={p}: {len(holes)} unordered triples, p-2 holes "
              f"{min(holes)}..{max(holes)}, p-1 holes 0")
        if p <= 11:
            for h in product(heights, repeat=3):
                check_moments(p, h)
            print(f"p={p}: signed counts passed for {len(heights)**3} ordered triples")


if __name__ == "__main__":
    main()
