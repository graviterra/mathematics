"""Graviterra · Reconcile Appendix D's packed Lean witnesses with both source audits.

Run python3 -SB verify_census.py /path/to/palomar [--first /path/to/first/data.json].
Check both parity columns of every audit record against the Lean certificates.
The independent index summary lines use a different rejection order and are
not used here. Lean checks the packed witness arithmetic for the two slots.
The optional original is also reproduced byte for byte from the proof modules and
checked against the digest recorded here. Requires Python 3.10+ and no packages.
"""

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

SOURCE = "383f09cbeb2af91d69aab09721969dd19bf2c3f977270f25bf9c609677123840"
SIEVE = "8131f4edc84525e6169cc04d2fc7e6877c2683e9410d8cafddb4dc77fcbc1475"
BASE = 10**12


def require(ok, message):
    if not ok:
        raise ValueError(message)


def groups(text):
    parts = re.findall(
        r"^def group(\d+) : List ℕ := (\[[0-9,\s]+\])", text, re.MULTILINE
    )
    order = re.findall(r"^def residual : List ℕ := (.+)$", text, re.MULTILINE)
    require([int(i) for i, _ in parts] == list(range(21)), "unexpected groups")
    require(
        len(order) == 1
        and re.findall(r"group(\d+)", order[0]) == [i for i, _ in parts],
        "group order",
    )
    return [label for _, entries in parts for label in json.loads(entries)]


def catalogue(palomar):
    census = palomar / "04-census"
    joined = palomar / "04-joined" / "TetraStereo"
    sieve = (joined / "Sieve.lean").read_bytes()
    require(hashlib.sha256(sieve).hexdigest() == SIEVE, "unexpected sieve version")
    shared = sieve.decode().split("def unpack ", 1)[0]
    for file in [census / "TetraStereo/Census.lean", census / "Challenge.lean"]:
        require(file.read_text().startswith(shared), file)
    labels = groups(shared)
    require(len(labels) == len(set(labels)) == 1028, "duplicate or missing label")
    residual = palomar / "04-residual"
    require(groups((residual / "Challenge.lean").read_text()) == labels, residual)
    names = [f"Residue{i}.lean" for i in range(21)] + ["Residual.lean"]
    files = [residual / "TetraStereo" / name for name in names]
    require(groups("\n".join(f.read_text() for f in files)) == labels, "residual proof")
    for file in files:
        require(file.read_bytes() == (joined / file.name).read_bytes(), file)
    cases = {f"Case{i}.lean" for i in range(140)}
    copies = Counter()
    for branch in range(12):
        part = palomar / f"04-sieve{branch:02d}" / "TetraStereo"
        require((part / "Sieve.lean").read_bytes() == sieve, part)
        for file in part.glob("Case*.lean"):
            require(file.read_bytes() == (joined / file.name).read_bytes(), file)
            copies[file.name] += 1
    require(copies == Counter(cases), "sieve partition")
    # The larger comparison packages import the complete sieve as well.
    for proof in palomar.glob("04-*/TetraStereo/Joined.lean"):
        if proof.parent != joined:
            for name in cases | {"Sieve.lean"}:
                require(
                    (proof.parent / name).read_bytes() == (joined / name).read_bytes(),
                    (proof, name),
                )
    roots = re.findall(r"^def root\d+ : Root := (.+)$", shared, re.MULTILINE)
    require(len(roots) == 140, "root count")
    return (
        joined,
        [[int(x) for x in re.findall(r"\d+", r)] for r in roots],
        sorted(labels),
    )


def label(p, a, q):
    # The Lean parity chart uses a unit second coordinate.
    def encode(v):
        x, y, z, t = v
        if a[0] == 1:
            x, y = y, x
        return x + 1000 * (y + 1000 * (z + 1000 * t))

    return p * BASE**2 + BASE * encode(a) + encode(q)


def lean_slots(directory, *, numbered=False):
    """Read the two slots in the order used by the Lean test on each group."""
    slots = {}
    for k in range(21):
        file = directory / "TetraStereo" / f"Residue{k}.lean"
        source = file.read_text(encoding="utf-8")
        prefix = "" if numbered else "private "
        suffix = str(k) if numbered else ""
        declaration = f"{prefix}def proofs{suffix} : List Cert := "
        theorem = (
            f"{prefix}theorem accepts{suffix} : test group{k} proofs{suffix} = true"
        )
        require(source.count(declaration) == source.count(theorem) == 1, file)
        before, after = source.split(declaration)
        labels = json.loads(before.split(f"def group{k} : List ℕ := ", 1)[1])
        expr = after.split(theorem, 1)[0].replace("⟨", "[").replace("⟩", "]")
        # Some packed witnesses have over 10,000 decimal digits. Preserve
        # them as strings without changing the interpreter's safety limit.
        certs = json.loads(expr, parse_int=str)
        for key, (i, j, _, continuation) in zip(labels, certs, strict=True):
            pair = int(i), int(j)
            require(key not in slots and all(0 <= x < 16 for x in pair), (file, key))
            require(
                isinstance(continuation, list) and (i == j) == (not continuation),
                (file, key),
            )
            slots[key] = pair
    return slots


def audit_slot(a, slot):
    """Move the audit's first unit entry into Lean's second coordinate."""
    require(0 <= slot < 16, slot)
    if a[0] != 1:
        require(a[1] == 1, a)
        return slot
    return (slot & 12) | ((slot & 1) << 1) | ((slot & 2) >> 1)


def from_audit(path):
    result = {}
    branches = Counter()
    for line in path.read_text().splitlines():
        kind, *items = line.split()
        if kind == "index":
            continue
        require(kind in ("solo", "paired") and len(items) == 11, line)
        p, *v = map(int, items)
        a, q = v[:4], v[4:8]
        require(2 <= p <= 6 and all(0 <= x < p for x in a), line)
        require(all(p < x for x in q) and sum(q) <= 30 * p, line)
        key = label(p, a, q)
        pair = audit_slot(a, v[8]), audit_slot(a, v[9])
        require(key not in result and (kind == "solo") == (pair[0] == pair[1]), line)
        result[key] = pair
        branches[kind] += 1
    require(branches == {"solo": 1023, "paired": 5}, branches)
    return result


def check_slots(palomar, audit, labels, counts):
    claimed = from_audit(audit)
    require(sorted(claimed) == labels, "audit residual labels disagree")
    for project, numbered in [(palomar / "04-residual", False), (counts, True)]:
        actual = lean_slots(project, numbered=numbered)
        require(sorted(actual) == labels, (project, "residual labels disagree"))
        for key, pair in claimed.items():
            require(
                actual[key] == pair, (project, key, "Lean", actual[key], "audit", pair)
            )


def tops(a, u, n, p, i):
    for j in range(i if a[0] == a[1] else 0, n - i + 1):
        for k in range(j if a[1] == a[2] else 0, n - i - j + 1):
            for last in range(k if a[2] == a[3] else 0, n - i - j - k + 1):
                yield u[0] + i * p, u[1] + j * p, u[2] + k * p, u[3] + last * p


def classify(code, p, a, q, remaining):
    priced = sum(a) % p != 0 and sum(q) + min(q) > 30 * p
    if priced:
        require(code == 1, ("price", p, a, q))
        return "price"
    if code == 0:
        remaining.append(label(p, a, q))
        return "residual"
    require(code > 1, ("unexpected price rejection", p, a, q))
    y = tuple(code // (1000**i) % 1000 for i in range(4))
    m, r = sum(q) - p, sum(y)
    pivot = y[0] if a[0] == 1 else y[1]
    ok = (
        r > 0
        and any(x < b for x, b in zip(y, q, strict=True))
        and all(
            (x - pivot * g) % p == 0 and 0 <= r * b - m * x < m * p
            for x, g, b in zip(y, a, q, strict=True)
        )
    )
    require(ok, ("invalid anchor witness", p, a, q, y))
    return "anchor"


def inspect(joined, roots, remaining, totals):
    records = []
    for idx, row in enumerate(roots):
        p, a, u, n = row[0], row[1:5], row[5:9], row[9]
        source = (joined / f"Case{idx}.lean").read_text()
        expr = source.split(f"def data{idx} : List (List ℕ) := ", 1)[1].split(
            "theorem", 1
        )[0]
        blocks = json.loads(expr)
        require(len(blocks) == n + 1, ("layers", idx))
        codes = []
        for i, packed in enumerate(blocks):
            word = size = 0
            for q in tops(a, u, n, p, i):
                if size % 40 == 0:
                    require(word == 0, ("packing overflow", idx, i))
                    word = packed[size // 40]
                word, code = divmod(word, BASE)
                size += 1
                codes.append(code)
                totals[classify(code, p, a, q, remaining)] += 1
            require(
                word == 0 and len(packed) == (size + 39) // 40,
                ("packing length", idx, i),
            )
        records.append([p, a, u, n, codes])
    return json.dumps(records).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("palomar", type=Path)
    parser.add_argument("--first", type=Path, help="original first/data.json")
    parser.add_argument("--audit", type=Path, help="independent index_audit.log")
    parser.add_argument(
        "--counts", type=Path, help="override the 04-counts project directory"
    )
    args = parser.parse_args()
    audit = args.audit or args.palomar.parent / "independent-audit/index_audit.log"
    joined, roots, labels = catalogue(args.palomar)
    totals, remaining = Counter(), []
    data = inspect(joined, roots, remaining, totals)
    require(hashlib.sha256(data).hexdigest() == SOURCE, "reconstructed first/data.json")
    if args.first:
        require(data == args.first.read_bytes(), "byte mismatch with first/data.json")
    require(sorted(remaining) == labels, "residual labels disagree")
    check_slots(args.palomar, audit, labels, args.counts or args.palomar / "04-counts")
    require(totals == {"price": 300292, "anchor": 833716, "residual": 1028}, totals)
    print("Graviterra · Appendix D · Independent reconciliation of certificate data")
    print("Sieve.lean SHA-256", SIEVE)
    print("Reconstructed first/data.json SHA-256", SOURCE)
    print("index_audit.log SHA-256", hashlib.sha256(audit.read_bytes()).hexdigest())
    print("PASS. 12 sieve projects and 140 packed case files match 04-joined.")
    print(
        "PASS. 1,135,036 entries, 300,292 price rejections and 833,716 valid obstructing points."
    )
    print(
        "PASS. 1,028 distinct labels agree in 04-census, 04-residual, the packed cases and the audit."
    )
    print(
        "PASS. Both parity slots match 04-residual and 04-counts on every audit label."
    )
    print(
        "The independent audit and the Lean certificates agree on 1,023 solo and 5 paired."
    )


if __name__ == "__main__":
    main()
