"""Exact checks for a pair of spin-half models with an isospectral reflection change.

Run with Python 3 and SymPy. D denotes a squared Euclidean distance. The first
model uses the assumed exchange law J = D - 2 once per undirected bond. The
second adds a fourth site and uses J = D on all six bonds. In an ordered-pair
convention the entry in each direction would be J/2. Neither law is calibrated
to any compound. Reflection R exchanges sites 1 and 2 throughout.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations

import sympy as sp

Q = sp.Rational
t, z = sp.symbols("t z", real=True)
u = 3 * t**2 - t + 1
v = 3 * t**2 + t / 2 + 1
A = -9 * t**2 / 4 + 3 * t / 4 + Q(3, 4)
B = A.subs(t, -t)
C = 9 * t**2 / 4 - Q(3, 4)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)


def check(ok: object, label: str) -> None:
    if not ok:
        raise AssertionError(label)


def identity(a: sp.Expr, b: sp.Expr | int, label: str) -> None:
    check(sp.cancel(a - b) == 0, label)


def geometry() -> None:
    """Certify the triangle for every real t, and the tetrahedron for |t| ≤ 1."""
    # Place the base at (±sqrt(u)/2,0,0) and the apex at (0,h,0).
    h2 = v - u / 4
    identity(u, 3 * (t - Q(1, 6)) ** 2 + Q(11, 12), "base")
    identity(h2, 9 * (t + Q(1, 6)) ** 2 / 4 + Q(11, 16), "altitude")
    # The circumcenter (0,y,0) has y*h = w. Check both squared radii.
    w = (2 * v - u) / 4
    radius2 = v**2 / (4 * v - u)
    identity(u / 4 + w**2 / h2, radius2, "radius to base")
    identity((h2 - w) ** 2 / h2, radius2, "radius to apex")
    # Since 2v > u and v > 0, radius² < v/2 ≤ 9/4 on [-1,1].
    # Thus the fourth point (0,y,sqrt(6-radius²)) is strictly off the plane.
    identity(2 * v - u, 3 * (t + Q(1, 3)) ** 2 + Q(2, 3), "radius bound")
    identity(Q(9, 2) - v, 3 * (1 - t**2) + (1 - t) / 2, "side bound")
    identity(v / 2 - radius2, v * (2 * v - u) / (2 * (4 * v - u)), "clearance")
    # Reflection in the yz-plane swaps exactly the first two sites.
    left = sp.Matrix([-sp.sqrt(u) / 2, 0, 0])
    right = sp.Matrix([sp.sqrt(u) / 2, 0, 0])
    apex = sp.Matrix([0, sp.sqrt(h2), 0])
    fourth = sp.Matrix([0, w / sp.sqrt(h2), sp.sqrt(6 - radius2)])
    points = [left, right, apex, fourth]
    mirror = sp.diag(-1, 1, 1)
    check([mirror * p for p in points] == [right, left, apex, fourth], "reflection")
    for i, j in combinations(range(4), 2):
        diff = points[i] - points[j]
        expected = 6 if j == 3 else (u if j == 1 else v)
        identity(diff.dot(diff), expected, "squared spatial distance")
    print("Geometry verified for the triangle on R and tetrahedron on [-1,1].")


def swap(n: int, i: int, j: int) -> sp.Matrix:
    """Permutation on the binary tensor basis in left-to-right site order."""
    result = sp.zeros(2**n)
    for k in range(2**n):
        bits = list(format(k, f"0{n}b"))
        bits[i], bits[j] = bits[j], bits[i]
        result[int("".join(bits), 2), k] = 1
    return result


def squared_spin(sites: list[list[sp.Matrix]]) -> sp.Matrix:
    zero = sp.zeros(sites[0][0].rows)
    return sum((sum(axis, zero) ** 2 for axis in zip(*sites)), zero)


@dataclass(frozen=True)
class Sector:
    projector: sp.Matrix
    energy: sp.Expr
    spin: sp.Rational
    dimension: int
    parity: int


@dataclass(frozen=True)
class Model:
    n: int
    hamiltonian: sp.Matrix
    mirror: sp.Matrix
    casimir: sp.Matrix
    sectors: list[Sector]
    target: sp.Rational


def construct(n: int) -> Model:
    """Make the Hamiltonian independently from Kronecker products of Pauli matrices."""
    one = sp.eye(2**n)
    zero = sp.zeros(2**n)
    sites = [
        [
            sp.kronecker_product(*(p if j == i else sp.eye(2) for j in range(n))) / 2
            for p in PAULI
        ]
        for i in range(n)
    ]
    H = zero
    for i, j in combinations(range(n), 2):
        h = sum((a * b for a, b in zip(sites[i], sites[j])), zero)
        check(h == swap(n, i, j) / 2 - one / 4, "Pauli/swap normalization")
        distance2 = 6 if j == 3 else (u if j == 1 else v)
        J = distance2 - 2 if n == 3 else distance2
        H = H + J * h
    R = swap(n, 0, 1)
    S2 = squared_spin(sites)
    triangle = squared_spin(sites[:3])
    qa = (one - R) / 2
    qc = (triangle - 3 * one / 4) / 3
    qb = one - qa - qc
    if n == 3:
        sectors = [
            Sector(qa, A, Q(1, 2), 2, -1),
            Sector(qb, B, Q(1, 2), 2, 1),
            Sector(qc, C, Q(3, 2), 4, 1),
        ]
        return Model(n, H, R, S2, sectors, Q(1, 2))
    p0 = (S2 - 2 * one) * (S2 - 6 * one) / 12
    p1 = S2 * (6 * one - S2) / 8
    p2 = one - p0 - p1
    sectors = [
        Sector(qa * p0, A - 6, Q(0), 1, -1),
        Sector(qb * p0, B - 6, Q(0), 1, 1),
        Sector(qc * p1, C - 6, Q(1), 3, 1),
        Sector(qa * p1, A, Q(1), 3, -1),
        Sector(qb * p1, B, Q(1), 3, 1),
        Sector(qc * p2, C + 6, Q(2), 5, 1),
    ]
    return Model(n, H, R, S2, sectors, Q(0))


def spectrum(model: Model) -> None:
    """Prove all sector identities symbolically, including excited levels and ties."""
    H, R, S2 = model.hamiltonian, model.mirror, model.casimir
    zero = sp.zeros(H.rows)
    check(R.H == R and R * R == sp.eye(H.rows), "common unitary involution")
    check((R * H - H * R).expand() == zero and R * S2 == S2 * R, "site symmetry")
    permutation = [1, 0, 2] if model.n == 3 else [1, 0, 2, 4, 3, 5]
    check(sum((s.projector for s in model.sectors), zero) == sp.eye(H.rows), "complete")
    for i, s in enumerate(model.sectors):
        p = s.projector
        check(p.H == p and p.trace() == s.dimension, "orthogonal projector rank")
        for j, other in enumerate(model.sectors):
            check(p * other.projector == (p if i == j else zero), "idempotents")
        check(R * p == s.parity * p, "mirror")
        check(S2 * p == s.spin * (s.spin + 1) * p, "spin")
        check((H * p - s.energy * p).expand() == zero, "Hamiltonian")
        # This permutation preserves every ordinary and spin-resolved moment.
        partner = model.sectors[permutation[i]]
        identity(s.energy.subs(t, -t), partner.energy, "energy at opposite parameter")
        check(
            (s.spin, s.dimension) == (partner.spin, partner.dimension), "multiplicity"
        )
    identity(
        (R * (H - H.subs(t, -t))).trace(),
        -(6 if model.n == 3 else 12) * t,
        "first twisted moment",
    )
    print(f"{model.n} sites. Exact (energy, spin, dimension, mirror sign)")
    for s in model.sectors:
        print(s.energy, s.spin, s.dimension, s.parity)


def phases(model: Model) -> None:
    """Check the entire lower envelope by polynomial inequalities, with equality allowed."""
    identity(A - B, 3 * t / 2, "doublet order")
    identity(A - C, -3 * (2 * t + 1) * (3 * t - 2) / 4, "A/C order")
    identity(B - C, -3 * (2 * t - 1) * (3 * t + 2) / 4, "B/C order")
    expected = [
        sp.Interval(-sp.oo, -Q(1, 2)),
        sp.Interval(Q(1, 2), sp.oo),
        sp.Interval(-Q(1, 2), Q(1, 2)),
    ]
    # The matrix inequalities extend to all real t. For the tetrahedron we
    # assert a geometric interpretation only on the interval checked above.
    for i, s in enumerate(model.sectors):
        actual = sp.reduce_inequalities(
            [s.energy <= other.energy for other in model.sectors], t
        ).as_set()
        check(actual == (expected[i] if i < 3 else sp.EmptySet), "ground region")
    print("Ground order A, C, B with ties at -1/2 and +1/2.")


def conjugacy(model: Model) -> None:
    """An exact rational similarity that preserves S² but changes the site action."""
    H, R, S2 = model.hamiltonian, model.mirror, model.casimir
    one = sp.eye(H.rows)
    zero = sp.zeros(H.rows)
    L = R * swap(model.n, 0, 2)
    P = (one + L + L**2) / 3
    W = one + 4 * L - 2 * L**2
    V = (one + 2 * L**2) / 9
    X = (R * L + R * L**2 - 2 * R) / 4
    check(L**3 == one and R * L == L**2 * R, "dihedral relations")
    check(W * V == V * W == one, "inverse")
    check(W * R * V == (2 * P - one) * R, "changed mirror action")
    check(W * S2 == S2 * W, "total spin preserved")
    check((H - H.subs(t, -t) - 2 * t * X).expand() == zero, "odd exchange term")
    check((W * H * V - H.subs(t, -t)).expand() == zero, "isospectral family")


def recover(moments: list[sp.Expr], n: int) -> list[sp.Expr]:
    """Solve the normalized residuals by ascending degree, using only traces."""
    rhs = -sp.Matrix(moments[1 : n + 1])
    if rhs.is_zero_matrix:
        return [sp.S.One]
    for degree in range(1, n):
        matrix = sp.Matrix(n, degree, lambda i, j: moments[i + j + 2])
        solutions = sp.linsolve((matrix, rhs))
        if solutions != sp.EmptySet:
            (solution,) = solutions
            check(not solution.free_symbols, "unique minimal filter")
            return [sp.S.One, *solution]
    raise AssertionError("no normalized filter of degree below the dimension")


def check_residuals(
    model: Model, coeff: list[sp.Expr], K: sp.Matrix, M: sp.Matrix
) -> sp.Expr:
    """Compute the shifted moments from the matrix, without sector energies."""
    n = K.rows
    power = sp.eye(n)
    moments, twisted = [], []
    for i in range(2 * n):
        moments.append(power.trace())
        if i < n:
            twisted.append((model.mirror * power).trace())
        power = power * K
    check(recover(moments, n) == coeff, "trace reconstruction")

    def residual(seq: list[sp.Expr], i: int) -> sp.Expr:
        return sum(c * seq[i + j] for j, c in enumerate(coeff))

    for i in range(n):
        check(residual(moments, i + 1) == 0, "moment residual")
    mirror = (model.mirror * M).trace()
    check(residual(moments, 0) == M.trace(), "ordinary mass")
    check(residual(twisted, 0) == mirror, "twisted trace")
    return mirror


def filter_test(model: Model, x: sp.Rational, e: sp.Rational, kind: str) -> None:
    """Check all residuals, the polynomial operator, traces and spin selection."""
    N = 2**model.n
    one = sp.eye(N)
    zero = sp.zeros(N)
    values = [s.energy.subs(t, x) for s in model.sectors]
    gaps = sorted({value - e for value in values if value != e})
    f = sp.Poly(sp.prod(1 + z / gap for gap in gaps), z)
    coeff = list(reversed(f.all_coeffs()))
    check(coeff[0] == 1 and f.degree() < N, "normalization")
    K = e * one - model.hamiltonian.subs(t, x)
    M = sum((c * K**j for j, c in enumerate(coeff)), zero)
    expected = sum((s.projector for s, w in zip(model.sectors, values) if w == e), zero)
    check(K * M == zero and M == expected, "projector including ties")
    mirror = check_residuals(model, coeff, K, M)
    C2 = model.casimir
    target = (
        one + (Q(3, 4) * one - C2) / 3
        if model.n == 3
        else (one - C2 / 2) * (one - C2 / 6)
    )
    joint = (target * M).trace()
    check(
        joint
        == sum(
            s.dimension
            for s, value in zip(model.sectors, values)
            if s.spin == model.target and value == e
        ),
        "target spin",
    )
    # All three controls pass the residuals. Mass and signs are distinct checks.
    check((M.trace() != 0) == (kind != "absent"), "absent-level control")
    check(bool(min(coeff) >= 0) == (kind != "excited"), "excited-level control")
    if kind == "ground":
        check(min(values) == e, "ground label")
        if x in (-1, 0, 1):
            expected_traces = {3: (-2, 4, 2), 4: (-1, 3, 1)}
            check(mirror == expected_traces[model.n][int(x) + 1], "sample character")
    print(
        f"{kind} t={x} E={e} filter={coeff} rank={M.trace()} mirror={mirror} target={joint}"
    )


def centered_triangle() -> None:
    """Check the general coupling normalization and two spectral invariants."""
    a, x, y, r = sp.symbols("a x y r", real=True)
    z0 = -x - y
    one = sp.eye(16)
    zero = sp.zeros(16)
    R = swap(4, 0, 1)
    L = R * swap(4, 0, 2)
    P = (one + L + L**2) / 3
    check(L**3 == one and R * L == L**2 * R, "base triangle action")
    bonds = [R, R * L, R * L**2]
    check(
        bonds == [swap(4, 0, 1), swap(4, 0, 2), swap(4, 1, 2)], "ordered transpositions"
    )
    sides = [a + x, a + y, a + z0]
    weights = sides + [r] * 3
    edges = bonds + [swap(4, i, 3) for i in range(3)]
    H = sum((j * (p / 2 - one / 4) for j, p in zip(weights, edges)), zero)
    D = x * R + y * R * L + z0 * R * L**2
    background = H.subs({x: 0, y: 0})
    check((H - background - D / 2).expand() == zero, "centered exchange")
    for g in (R, L):
        check((background * g - g * background).expand() == zero, "background symmetry")
    q = x**2 + y**2 + z0**2
    check((D**2 - 3 * q * (one - P) / 2).expand() == zero, "radial square")
    polarized = sp.eye(16)[:, 0]
    check(
        (H * polarized - sum(weights) * polarized / 4).expand() == sp.zeros(16, 1),
        "polarized level",
    )
    identity((H**2).trace(), 3 * sum(j**2 for j in weights), "second moment")
    # The constant term varies affinely with squared volume for realizable inputs.
    base_sum = sum(sides)
    base_sq = sum(j**2 for j in sides)
    gram = sp.Matrix(
        [
            [r, r - sides[0] / 2, r - sides[1] / 2],
            [r - sides[0] / 2, r, r - sides[2] / 2],
            [r - sides[1] / 2, r - sides[2] / 2, r],
        ]
    )
    volume2 = gram.det() / 36
    identity(
        r * (base_sum**2 - 2 * base_sq) - 144 * volume2,
        sp.prod(sides),
        "cubic constant",
    )
    m = 2 * q / 3
    center = (r * (3 * a**2 - 2 * q) - a**3 + a * q / 2) / 144
    score = 576 * (volume2 - center)
    identity(score, -4 * x * y * z0, "volume residual")
    identity(
        m**3 - score**2,
        Q(16, 27) * (x - y) ** 2 * (y - z0) ** 2 * (z0 - x) ** 2,
        "discriminant",
    )
    print("Centered triangle, spectral invariants and cubic discriminant verified.")


def main() -> None:
    geometry()
    centered_triangle()
    for n in (3, 4):
        model = construct(n)
        conjugacy(model)
        spectrum(model)
        phases(model)
        for x in map(Q, [-1, "-2/3", "-1/2", 0, "1/2", "2/3", 1]):
            e = min(s.energy.subs(t, x) for s in model.sectors)
            filter_test(model, x, e, "ground")
        shift = 0 if n == 3 else 6
        filter_test(model, Q(0), Q(-1 - shift), "absent")
        filter_test(model, Q(0), Q(3, 4) - shift, "excited")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
