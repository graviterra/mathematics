"""Check every normalized cyclic Fano lift at depths 2, 3 and 4."""
from itertools import product


def det(x, y, z):
    a, b, c = x
    d, e, f = y
    g, h, i = z
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)


def cost(value, depth):
    # log2 size of image of multiplication by value modulo 2**depth.
    low = value & -value
    return max(0, depth + 1 - low.bit_length()) if low else 0


def check(depth):
    # Fix axes and normalize G to (1,1,1). Each of D,E,F has a unit
    # coordinate fixed to 1. The remaining entries are lifts of binary data.
    a, b, c, g = (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)
    best_sum, best_max = 7*depth, depth
    equality, count = 0, 0
    for p, q, r, s, t, u in product(range(0, 1 << depth, 2), repeat=6):
        d, e, f = (1, p+1, q), (1, r, s+1), (t, 1, u+1)
        vals = (det(a, b, d), det(a, c, e), det(b, c, f), det(a, f, g),
                det(b, e, g), det(c, d, g), det(d, e, f))
        scores = tuple(cost(v, depth) for v in vals)
        best_sum = min(best_sum, sum(scores))
        best_max = min(best_max, max(scores))
        equality += sum(scores) == depth-1
        count += 1
    assert count == 2**(6*(depth-1))
    assert best_max == best_sum == depth-1
    assert equality == 7
    print(f"Z/{2**depth}Z | {count} normalized lifts | least total {best_sum} | "
          f"least maximum {best_max} | {equality} total minimizers")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    for n in (2, 3, 4):
        check(n)
