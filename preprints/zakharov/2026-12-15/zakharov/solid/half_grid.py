import sys
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path

directions = sorted(
    [(a, b) for a in range(-4, 5) for b in range(-4, 5) if gcd(a, b) == 1],
    key=lambda t: sum(map(abs, t)),
)


def slots(x, y):
    if 0 <= x and 0 <= y and x + y <= 4:
        yield 1
    if 0 <= x + y <= 4 and -2 <= x - y <= 2:
        yield 2
    if 0 <= y and -2 <= x - y and x + y <= 4:
        yield 3
    if 0 <= y and -2 <= 2 * x - y and 2 * x + y <= 6:
        yield 4


def fits(s, w):
    forms = []
    for a, b in directions:
        v = [a * x + b * y for x, y in s]
        m = min(v)
        n = max(v)
        if n - m < w:
            return ("thin", a, b, m)
        if n - m <= 6:
            forms.append((a, b, m, n, v))
    for a, b, m, n, v in forms:
        if m // 2 * 2 + 2 >= n:
            return ("strip", a, b, -(m // 2))
    for a, b, m, n, v in forms:
        for c, d, l, h, u in forms:
            if abs(a * d - b * c) != 1:
                continue
            for i in range((-2 - m + 1) // 2, (4 - n) // 2 + 1):
                for j in range((-1 - l + 1) // 2, (4 - h) // 2 + 1):
                    poss = {1, 2, 3, 4}
                    for x, y in zip(v, u):
                        poss.intersection_update(slots(x + 2 * i, y + 2 * j))
                        if not poss:
                            break
                    if poss:
                        return ("fit", min(poss), a, b, c, d, i, j)


def bands(o, t):
    x, y = o
    u, z = t
    for a in range(y + 1, z):
        if a % 2:
            continue
        b = x * (z - a) + u * (a - y)
        L = 2 * (z - y)
        yield [(a, k) for k in range((b - 1) // L, b // L + 1)]


def ok(p, q, f):
    if p[1] > q[1]:
        return ok(q, p, f)
    x, y = p
    u, z = q
    return all(
        2 * k * (z - y) <= x * (z - a) + u * (a - y) <= (2 * k + 2) * (z - y)
        for a, k in f
        if y <= a <= z
    )


def branch(s, w, f):
    ans = fits(s, w)
    if ans:
        return ans
    bad = [(a, b) for a in s for b in s if a < b and not ok(a, b, f)]
    if not bad:
        raise ValueError(s, w, f)
    degree = Counter(p for edge in bad for p in edge)
    a = max(s, key=lambda p: degree[p])
    return (
        "cut",
        a,
        branch([p for p in s if p != a], w, f),
        branch([p for p in s if ok(p, a, f)], w, f),
    )


def paths(t):
    yield t[0]
    if t[0] == "cut":
        yield from paths(t[2])
        yield from paths(t[3])


def frames():
    for w in range(2, 5):
        for x, y, d in product(range(2), range(2), range(w // 2 + 1)):
            if w == 2 and y == 0:
                continue
            yield (x, y, d, w)


def solve():
    for x, y, d, w in frames():
        o = (x, y)
        t = (x + d, y + w)
        for f in product(*bands(o, t)):
            s = [
                p
                for p in product(range(-8, 12), range(y, y + w + 1))
                if ok(o, p, f) and ok(p, t, f)
            ]
            yield (x, y, d, w), f, s, branch(s, w, f)


def matrix(a, b, c, d):
    return f"![![{a},{b},0],![{c},{d},0],![0,0,1]]"


def num(x):
    return str(x) if x >= 0 else f"({x})"


def lean(t):
    if t[0] == "thin":
        return "(.thin " + " ".join(map(num, t[1:])) + ")"
    if t[0] == "cut":
        _, (x, y), l, r = t
        return f"(.cut ({x},{y}) {lean(l)} {lean(r)})"
    if t[0] == "strip":
        _, a, b, i = t
        c, d = next((c, d) for c, d in directions if a * d - b * c == 1)
        j = 0
        k = ".strip"
    else:
        _, kind, a, b, c, d, i, j = t
        k = ".triangle" if kind == 1 else f"(.compact {kind - 2} (by decide))"
    g = a * d - b * c
    mat = matrix(a, b, c, d)
    inv = matrix(d * g, -b * g, -c * g, a * g)
    return f"(.fit ⟨{mat},![{i},{j},0],{inv}⟩ {k})"


def main(dest):
    groups = {}
    for (p, q, d, w), f, _, tree in solve():
        a = f[0][1]
        b = f[1][1] if len(f) == 2 else 0
        groups.setdefault((p, q, w), []).append((d, a, b, lean(tree)))
    imports = []
    namespace = "namespace Zakharov.Slice.Half"
    end = "end Zakharov.Slice.Half"
    for (p, q, w), data in sorted(groups.items()):
        code = f"{p}{q}{w}"
        mod = f"GeoHalfGrid{code}"
        imports.append("import TetraStereo.Combinatorics." + mod)
        ors = " ∨\n      ".join(f"(d = {d} ∧ a = {a} ∧ b = {b})" for d, a, b, _ in data)
        cases = " | ".join(["⟨rfl,rfl,rfl⟩"] * len(data))
        lines = [
            "import TetraStereo.Combinatorics.GeoHalfBox",
            "",
            namespace,
            "set_option maxRecDepth 8000",
            "set_option maxHeartbeats 4000000",
            f"theorem frame{code} (d a b : ℤ) (h : admits {p} {q} d {w} a b) :",
            f"    Handled {p} {q} d {w} a b := by",
            f"  have key : {ors} := by",
            "    norm_num [admits] at h",
            "    omega",
            "  rcases key with " + cases,
        ]
        for _, _, _, tree in data:
            lines.append(f"  · exact ⟨{tree},by decide +kernel⟩")
        (dest / (mod + ".lean")).write_text("\n".join([*lines, "", end, ""]))
    ors = " ∨\n      ".join(
        f"(p = {p} ∧ q = {q} ∧ w = {w})" for p, q, w in sorted(groups)
    )
    cases = " | ".join(["⟨rfl,rfl,rfl⟩"] * len(groups))
    lines = [
        *imports,
        "",
        namespace,
        "theorem narrow_cases (p q d w a b : ℤ) (h : admits p q d w a b) : Handled p q d w a b := by",
        f"  have key : {ors} := by",
        "    unfold admits at h",
        "    omega",
        "  rcases key with " + cases,
    ]
    for p, q, w in sorted(groups):
        lines.append(f"  · exact frame{p}{q}{w} d a b h")
    (dest / "GeoHalfGrid.lean").write_text(
        "\n".join([*lines, "", "assert_kernel_only narrow_cases", end, ""])
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
