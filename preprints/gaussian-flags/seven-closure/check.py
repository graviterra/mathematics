"""Small exact checks over Z/(2**n). Run with Python 3.10 or newer.

All matrices are tuples of columns. Length means log base 2 of image size.
The larger tensor cases use the invariant two-dimensional block of the
actual exterior shear. No sampling, floating point, or third-party code.
"""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb, prod


def require(ok, *where):
    if not ok:
        raise ValueError(f"check failed at {where}")


def length(columns, n):
    """Smith elimination by a pivot of minimum 2-adic valuation."""
    modulus = 1 << n
    rows = [[x % modulus for x in row] for row in zip(*columns, strict=True)]
    total = 0
    while rows and rows[0]:
        pivot = min(
            ((x & -x, i, j) for i, row in enumerate(rows)
             for j, x in enumerate(row) if x),
            default=None,
        )
        if pivot is None:
            break
        power, i, j = pivot
        top = rows.pop(i)
        unit_inverse = pow(top.pop(j) // power, -1, modulus)
        top = [(x * unit_inverse) % modulus for x in top]
        for row in rows:
            scale = row.pop(j) // power
            if scale:
                for k, v in enumerate(top):
                    row[k] = (row[k] - scale * v) % modulus
        # The pivot column has now been cleared. Clearing its row by
        # column operations does not change the remaining rectangle.
        total += n + 1 - power.bit_length()
    return total


def check_smith():
    for a, b, c, d in product(range(4), repeat=4):
        image = {((a*x + b*y) % 4, (c*x + d*y) % 4)
                 for x, y in product(range(4), repeat=2)}
        require(2**length(((a, c), (b, d)), 2) == len(image), a, b, c, d)
    print("Smith images checked by enumeration over Z/4", 4**4)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def multiply(left, right):
    rows = tuple(zip(*left, strict=True))
    return tuple(tuple(dot(row, col) for row in rows) for col in right)


def exterior(matrix):
    """Expand the wedge in increasing basis order, including all signs."""
    columns = []
    for mask in range(8):
        vector = [1] + [0]*7
        for j, col in enumerate(matrix):
            if not mask & (1 << j):
                continue
            out = [0]*8
            for old, v in enumerate(vector):
                for i, x in enumerate(col):
                    if not old & (1 << i):
                        inversions = (old >> (i+1)).bit_count()
                        out[old | (1 << i)] += (-1)**inversions * x * v
            vector = out
        columns.append(tuple(vector))
    return tuple(columns)


P, Q, R = AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
X, S, T = ((-1, -1, 0), Q, R), (Q, P, R), (P, R, Q)
RAW_G = multiply(X, multiply(T, X))
# Negating the first column leaves its exterior inclusion flag unchanged.
G = (tuple(-x for x in RAW_G[0]), *RAW_G[1:])
TG = multiply(T, G)
BITS = tuple(product(range(2), repeat=3))[1:]


def selected(columns, axis, positive):
    return tuple(c for j, c in enumerate(columns) if bool(j & (1 << axis)) == positive)


def kernel_exterior(u):
    """Λ(ker u) for the actual zero-one covector, before reducing mod 2**n."""
    pivot = u.index(1)
    unit = AXES[pivot]
    kernel = tuple(tuple(a - u[j]*b for a, b in zip(col, unit))
                   for j, col in enumerate(AXES) if j != pivot)
    return exterior(kernel + (unit,))[:4]


def frame_checks():
    require(G[0] == (-1, -1, 1) and TG[0] == (-1, 1, -1), "lifts")
    s, t, x = map(exterior, (S, T, X))
    require(s[3][3] == t[6][6] == x[3][3] == -1, "wedge signs")
    for z in (s, t, x):
        require(multiply(z, z) == exterior(AXES), "involution")
    for z in (t, x):
        require(multiply(s, multiply(z, s)) == multiply(z, multiply(s, z)), "braid")
    require(multiply(x, multiply(t, x)) == exterior(RAW_G), "G orientation")
    n = 3
    frames = differing = 0
    for frame in permutations(BITS, 3):
        lifted = exterior(frame)
        if lifted[7][7] % 2 == 0:
            continue
        frames += 1
        require(length(lifted, n) == 8*n, "exterior basis", frame)
        for i, v in enumerate(frame):
            u, = (w for w in BITS if tuple(dot(w, p) % 2 for p in frame) == AXES[i])
            positive = selected(lifted, i, True)
            negative = selected(lifted, i, False)
            canonical = kernel_exterior(u)
            require(length(positive + canonical, n) == 8*n, "opposite", v, u)
            defect = length(negative + canonical, n) - 4*n
            require(0 <= defect <= 4*(n-1), "dual lift", frame, i)
            differing += defect > 0
        g, tg = (multiply(lifted, exterior(z)) for z in (G, TG))
        for z, image in ((G, g), (TG, tg)):
            require(image == exterior(multiply(frame, z)), "functorial signs", frame)
        cols = selected(g, 0, True) + selected(tg, 0, True)
        require(length(cols, n) - 4*n == 2*(n-1), "relabelled gap", frame)
    require(frames == 168 and differing > 0, "frames")
    print("binary frames with signed exterior and G,TG checks over Z/8", frames)
    print("nonzero actual-dual vs zero-one dual gaps", differing, "of", 3*frames)


def direct_cut(matrix, m, threshold):
    """Uncompressed exterior tensor columns for the selected monomials."""
    columns = exterior(matrix)
    for word in product(range(8), repeat=m):
        if sum(i & 1 for i in word) >= threshold:
            yield tuple(prod(row) for row in product(*(columns[i] for i in word)))


@cache
def active_loss(n, active, threshold):
    """Length of the new upper cut projected onto the old lower rows.

    In the basis (G[0], f=(0,1,-1), R), TG[0]=G[0]+2f. On slots with
    exactly one of G[0],f, the shear replaces a chosen subset of occupied
    positions by f. Its coefficient is 2**(number replaced).
    """
    if threshold <= 0 or threshold > active:
        return 0
    masks = range(1 << active)
    low = [x for x in masks if x.bit_count() < threshold]
    high = [x for x in masks if x.bit_count() >= threshold]
    columns = tuple(
        tuple(1 << (x ^ y).bit_count() if y & x == y else 0 for y in low)
        for x in high
    )
    return length(columns, n)


def loss(n, m, threshold):
    # Inactive slots contain both or neither of the pair. Both contributes
    # one to either score. The independent spectator gives 2**m copies.
    return (1 << m) * sum(
        comb(m, active) * comb(m-active, both)
        * active_loss(n, active, threshold-both)
        for active in range(m+1) for both in range(m-active+1)
    )


def tensor_checks():
    f = (0, 1, -1)
    require(abs(exterior((G[0], f, R))[7][7]) == 1, "shear basis")
    require(tuple(x + 2*y for x, y in zip(G[0], f)) == TG[0], "shear")
    cases = direct = nonzero = 0
    for m in range(1, 9):
        for k in range(m+2):
            if m <= 2:
                a, b = (tuple(direct_cut(z, m, k)) for z in (G, TG))
            for n in range(1, 7):
                defect = loss(n, m, k)
                if m <= 2:
                    known = n * 4**m * sum(comb(m, j) for j in range(k, m+1))
                    require(length(a, n) == length(b, n) == known, "cut size", n, m, k)
                    require(length(a+b, n) - known == defect, "full matrix", n, m, k)
                    direct += 1
                bound = 4**m * sum((n-j)*comb(m, k-j)
                                  for j in range(1, n) if 0 <= k-j <= m)
                require(0 <= defect <= bound, "nilpotent bound", n, m, k)
                require(2*defect <= n*(n-1)*4**m*comb(m, m//2), "symmetric", n, m, k)
                nonzero += defect > 0
                cases += 1
    require(nonzero > 0, "nonzero finite loss")
    print("tensor thresholds incl. endpoints for N=1..6, m=1..8", cases)
    print("direct full exterior checks", direct, "nonzero tensor losses", nonzero)
    for n, m, k in ((2, 1, 1), (3, 2, 1), (3, 8, 4)):
        d = loss(n, m, k)
        print(f"N={n} m={m} k={k} directed length={d} symmetric rank={Fraction(2*d,n*8**m)}")


if __name__ == "__main__":
    check_smith()
    frame_checks()
    tensor_checks()
