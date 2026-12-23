"""Graviterra. Independent exact exclusion for simple four-dimensional tops.

Run python3 -SB index_audit.py in this directory. This audit requires only the
standard library. The proof and the meaning of each integer operation appear
in the accompanying note. It imports no previous search or certificate.
"""

from itertools import combinations, permutations, product
from math import gcd, prod

ORIGIN = (0, 0, 0, 0)
D = range(4)


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v, strict=True))


def le(u, v):
    return all(x <= y for x, y in zip(u, v, strict=True))


def criterion(success):
    if not success:
        raise ArithmeticError("Arithmetic consistency check failed")


def cyclic(p):
    # Noncyclic can occur only for p = 4, with two independent half vectors.
    if p == 4:
        halves = [v for v in product((0, 2), repeat=4) if sum(v) > p]
        for u, v in combinations(halves, 2):
            criterion(sum(x % p for x in sub(u, v)) <= p)
    # Enumerate the subgroups themselves, modulo permutations.
    by_order = {}
    for v in product(range(p), repeat=4):
        span = frozenset(tuple(k * x % p for x in v) for k in range(p))
        if len(span) != p or any(sum(w) <= p for w in span if w != ORIGIN):
            continue
        generators = sorted({tuple(sorted(w)) for w in span if gcd(p, *w) == 1})
        a = generators[0]
        criterion(1 in a)
        by_order[a] = {tuple(k * x % p for x in a) for k in range(p)}
    for a, rows in sorted(by_order.items()):
        yield a, rows


def all_tops(p, a, rows):
    # Each scaled coordinate exceeds p and their sum is at most 30p.
    for row in sorted(rows):
        start = tuple(p + v if v else 2 * p for v in row)
        spare = (30 * p - sum(start)) // p
        # Bars and stars, with the fifth compartment equal to unused budget.
        for i, j, k, last in combinations(range(spare + 4), 4):
            t = (i, j - i - 1, k - j - 1, last - k - 1)
            if any(a[b] == a[b + 1] and t[b] > t[b + 1] for b in range(3)):
                continue
            yield tuple(start[r] + p * t[r] for r in D)


def cells(p, a, q):
    # Generate the anchor parallelepiped using the images of p*e_i and a.
    m = sum(q) - p
    modulus = p * m
    generators = (tuple(p * x for x in q), tuple(sum(a) * q[i] - m * a[i] for i in D))
    reached = {ORIGIN}
    todo = [ORIGIN]
    # Iteration visits appended elements in breadth-first order.
    for z in todo:
        for w in generators:
            zz = (
                (z[0] + w[0]) % modulus,
                (z[1] + w[1]) % modulus,
                (z[2] + w[2]) % modulus,
                (z[3] + w[3]) % modulus,
            )
            if zz in reached:
                continue
            s = sum(zz)
            if s <= modulus:
                return None
            r, b = divmod(s, p)
            criterion(b == 0)
            if any((r - m) * q[i] < zz[i] for i in D):
                return None
            reached.add(zz)
            todo.append(zz)
    criterion(len(todo) == m)
    out = []
    for z in todo[1:]:
        r = sum(z) // p
        e = tuple(r * q[i] - z[i] for i in D)
        criterion(all(x % m == 0 for x in e))
        y = tuple(x // m for x in e)
        criterion(sum(y) == r and le(q, y))
        out.append((z, y))
    return out


def inspect(p, a, rows, q, domain):
    if sum(a) % p and sum(q) + min(q) > 30 * p:
        return "weights"
    m = sum(q) - p
    axis = [tuple(p * int(i == j) for j in D) for i in D]
    pivot = a.index(1)

    def parity(x):
        t = x[pivot]
        b = tuple(x[i] - t * a[i] for i in D)
        criterion(all(t0 % p == 0 for t0 in b))
        return (t % 2 << pivot) + sum((b[i] // p % 2) << i for i in D)

    fixed = {parity(g): g for g in [ORIGIN, q] + axis}
    if len(fixed) < 6:
        return "fixed"
    cap = {k: tuple(u - p for u in q) for k in range(16) if k not in fixed}
    # Every mixed anchor point y imposes a parity-specific cap on an offset.
    req = [sub(y, q) for _, y in domain]
    req.extend(sub(sub(q, b), c) for b, c in combinations(axis, 2))
    for x in req:
        k = parity(x)
        if k in fixed:
            if not le(fixed[k], x):
                return "fixed"
        else:
            cap[k] = tuple(min(cap[k][i], x[i]) for i in D)

    def local(v, k):
        h = tuple(m * x - (sum(v) - p) * u for x, u in zip(v, q, strict=True))
        if min(h) >= 0:
            return None
        asks = [sub(sub(q, v), e) for e in axis]
        for j in D:
            if h[j] >= 0:
                continue
            d = -h[j] * p * m
            for z, y in domain:
                nums = tuple((z[j] - p * m) * h[i] - h[j] * z[i] for i in D)
                floors = tuple(n // d for n in nums)
                criterion(floors[j] == 1)
                if all(n % d == 0 for n in nums):
                    continue
                height = 1 + sum(floors)
                x = tuple(y[i] - height * q[i] + p * floors[i] for i in D)
                if min(x) < 0:
                    return None
                asks.append(x)
        constraints = {}
        for x in asks:
            s = parity(x)
            if s == k and not le(v, x):
                return None
            if s in fixed:
                if not le(fixed[s], x):
                    return None
            elif s != k:
                if s in constraints:
                    x = tuple(min(constraints[s][i], x[i]) for i in D)
                constraints[s] = x
        return constraints

    # Search each residue independently. Stop on the first impossible parity.
    options = {}
    for k in sorted(cap, key=lambda s: prod(x + 1 for x in cap[s])):
        options[k] = {}
        for f in sorted(rows):
            for v in product(*(range(f[i], cap[k][i] + 1, p) for i in D)):
                if parity(v) != k:
                    continue
                cert = local(v, k)
                if cert is not None:
                    options[k][v] = cert
        if not options[k]:
            print("solo", p, *a, *q, k, k, flush=True)
            return "single"
    for k, j in permutations(sorted(options), 2):
        if all(
            j in reqs and not any(le(v, reqs[j]) for v in options[j])
            for reqs in options[k].values()
        ):
            print("paired", p, *a, *q, j, k, flush=True)
            return "pair"
    raise ArithmeticError((p, a, q, options))


def main():
    for p in range(2, 7):
        count = {
            "lattices": 0,
            "tops": 0,
            "weights": 0,
            "cells": 0,
            "fixed": 0,
            "single": 0,
            "pair": 0,
        }
        for a, rows in cyclic(p):
            count["lattices"] += 1
            for q in all_tops(p, a, rows):
                count["tops"] += 1
                domain = cells(p, a, q)
                stage = "cells" if domain is None else inspect(p, a, rows, q, domain)
                count[stage] += 1
        print("index", p, count, flush=True)


if __name__ == "__main__":
    main()
