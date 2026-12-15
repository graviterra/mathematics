"""Read-only, offline checks for the Graviterra Mathematics review edition."""

import csv
import hashlib
import io
import json
import os
import re
import sys
import wave
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise ValueError(detail)


def data(name: str) -> str:
    return (ROOT / name).read_text(encoding="utf-8")


def records(name: str) -> list[dict[str, str]]:
    return list(csv.DictReader(io.StringIO(data(name))))


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_manifest() -> None:
    rows = data("verification/SHA256SUMS").splitlines()
    seen = set()
    for line in rows:
        checksum, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT) and name not in seen, name)
        require(digest(path) == checksum, f"Checksum mismatch in {name}")
        seen.add(name)
    needed = {
        "README.md",
        "OVERVIEW.pdf",
        "ARITHMETIC.pdf",
        "preprints/arithmetic/README.md",
        "verification/check.py",
        "catalogue/questions.csv",
        "preprints/library.csv",
        "formalizations/manifest.json",
        "formalizations/THEOREMS.md",
        "experiments/listen.zip",
    }
    require(needed <= seen, "Incomplete edition manifest")
    present = set()
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = [
            d
            for d in dirs
            if d
            not in {
                ".git",
                ".ruff_cache",
                ".lake",
                ".venv",
                "__pycache__",
                "tmp",
                "output",
            }
        ]
        for filename in files:
            rel = (Path(directory) / filename).relative_to(ROOT).as_posix()
            if (
                rel not in {".git", "verification/SHA256SUMS"}
                and filename != ".DS_Store"
            ):
                present.add(rel)
    require(
        seen == present, f"Unexpected or unlisted files: {sorted(seen ^ present)[:8]}"
    )
    print(f"Verified {len(seen)} file hashes")


def verify_catalogue() -> None:
    papers = records("preprints/library.csv")
    packages = {
        row.split("  ")[1]
        for row in data("verification/records/stereolib-packages.sha256").splitlines()
    }
    require(len(papers) == len({p["record"] for p in papers}) == 91, "Paper inventory")
    require(
        len(packages) == 87
        and packages == {name for p in papers for name in p["packages"].split()},
        "Package index",
    )
    for p in papers:
        require(digest(ROOT / p["pdf"]) == p["sha256"], p["pdf"])
    claims = records("catalogue/questions.csv")
    require(len(claims) == len({c["ID"] for c in claims}) == 277, "Catalogue IDs")
    require(len({c["subject"] for c in claims}) == 23, "Catalogue subjects")
    for c in claims:
        require(c["review"] in data("catalogue/" + c["ID"][0] + ".md"), c["ID"])
    print("91 Stereolib PDFs, 87 remote package references, 277 entries in 23 subjects")


def verify_register() -> None:
    catalogue = json.loads(data("formalizations/manifest.json"))
    families = catalogue["families"]
    index = data("formalizations/THEOREMS.md")
    sections = re.split(r"^## Family (\d{3})$", index, flags=re.MULTILINE)
    require(sections[1::2] == [f["id"] for f in families], "Theorem index sections")
    require(
        [x["id"] for x in families] == [f"{i:03}" for i in range(1, 21)],
        "Family coverage",
    )
    references = 0
    arithmetic = set()
    for family, section in zip(families, sections[2::2], strict=True):
        guide = data(family["guide"])
        require(guide.startswith("# " + family["id"]), family["id"])
        require(
            f"(../{family['guide'].removesuffix('README.md')})" in section,
            f"Missing guide in theorem index for {family['id']}",
        )
        revision = family.get("stereolib_commit", catalogue["stereolib_commit"])
        remote = f"https://github.com/graviterra/stereolib/blob/{revision}/"
        expected = []
        for d in family["declarations"]:
            prefix = "../" if d["edition"] == "local" else remote
            expected.append((d["name"], f"{prefix}{d['file']}#L{d['line']}"))
        listed = re.findall(r"^\| \[`([^`]+)`\]\(([^)]+)\)", section, re.MULTILINE)
        require(listed == expected, f"Theorem index for {family['id']}")
        if 12 <= int(family["id"]) <= 19:
            entry = family["entry"]
            revision = family["stereolib_commit"]
            require(re.fullmatch(r"[0-9a-f]{40}", revision) is not None, revision)
            for path in (family["study"], family["package"], entry["file"]):
                require(f"/{revision}/{path})" in guide, path)
            require(re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) is not None, entry)
            references += entry["assertions"]
        for decl in family["declarations"]:
            if decl["name"].startswith("ArithmeticReconstruction."):
                require(decl["edition"] == "local", decl["name"])
                require(decl["name"] not in arithmetic, decl["name"])
                arithmetic.add(decl["name"])
            if decl["edition"] == "local":
                require(digest(ROOT / decl["file"]) == decl["sha256"], decl["file"])
                line = data(decl["file"]).splitlines()[decl["line"] - 1]
                require(
                    line.startswith("theorem ")
                    and decl["name"].endswith("." + line.split()[1]),
                    line,
                )
    entries = records("formalizations/endpoints.csv")
    require(
        len(arithmetic) == 39
        and arithmetic
        == {r["name_as_written"] for r in entries if r["record"] == "arithmetic"},
        "Arithmetic declarations disagree with entry assertions",
    )
    for part, expected in (
        ("cages", 38),
        ("geometry", 50),
        ("empty-simplices", 30),
        ("arithmetic", 39),
    ):
        items = [r for r in entries if r["record"] == part]
        require(len({r["line"] for r in items}) == len(items) == expected, part)
        for entry in items:
            line = data("formalizations/" + entry["entry_file"]).splitlines()[
                int(entry["line"]) - 1
            ]
            require(line == "assert_kernel_only " + entry["name_as_written"], line)
    print(
        f"{len(families)} guides, 38 + 50 + 30 + 39 local entry checks and "
        f"{references} checks indexed from remote entry files. No compiler invoked."
    )


def check_arithmetic_package() -> None:
    notes = ROOT / "preprints/arithmetic/notes"
    files = {f.name for f in notes.iterdir() if f.is_file() and f.name != ".DS_Store"}
    numbered = {name for name in files if re.fullmatch(r"\d+-.*\.md", name)}
    index = data("preprints/arithmetic/notes/NOTE_INDEX.md")
    links = re.findall(r"\]\((\d+-[^)]+\.md)\)", index)
    require(set(links) == numbered, "Arithmetic note links")
    require(
        [int(name.split("-")[0]) for name in links] == list(range(1, 294)),
        "Arithmetic note sequence",
    )
    manifest = data("preprints/arithmetic/notes/SHA256SUMS").splitlines()
    require(len(manifest) == 756 and len(files) == 757, "Arithmetic inventory")
    seen = {"SHA256SUMS"}
    for row in manifest:
        checksum, name = row.split("  ", 1)
        require(name in files and name not in seen, name)
        require(digest(notes / name) == checksum, name)
        seen.add(name)
    package = ROOT / "verification/packages/arithmetic.zip"
    require(
        f"{digest(package)}  {package.name}"
        in data("verification/packages/SHA256SUMS").splitlines(),
        package.name,
    )
    with ZipFile(package) as z:
        paths = {f"arithmetic/{name}" for name in files}
        require(sorted(z.namelist()) == sorted(paths), "Arithmetic ZIP inventory")
        for name in files:
            require(z.read(f"arithmetic/{name}") == (notes / name).read_bytes(), name)
    print("293 numbered arithmetic notes, 756 inner digests and 757 matching ZIP files")


def orthogonal(a: tuple[int, ...], b: tuple[int, ...], modulus: int) -> bool:
    return sum(x * y for x, y in zip(a, b, strict=True)) % modulus == 0


def check_seven_readings() -> None:
    labels = {}
    for p in (11, 13, 17, 19, 23, 37, 41):
        labels[p] = tuple(
            int(p % m not in {x * x % m for x in range(m)}) for m in (3, 5, 7)
        )
    readings = {
        z: prod(p for p, label in labels.items() if orthogonal(z, label, 2))
        for z in product(range(2), repeat=3)
    }
    require(readings[0, 0, 0] == 1611580399, "Family 020 product")
    guide = data("families/020/README.md")
    for z, value in readings.items():
        if any(z):
            side = "Denominator" if sum(z) % 2 else "Numerator"
            require(f"| {''.join(map(str, z))} | {value:,} | {side} |" in guide, z)
    for p, label in labels.items():
        top = prod(v for z, v in readings.items() if orthogonal(z, label, 2))
        bottom = prod(v for z, v in readings.items() if not orthogonal(z, label, 2))
        require(top == bottom * p**4, p)
    print("All seven readings and all seven fourth-power identities match")


def check_shift_stencils() -> None:
    # Compare all direct sums with the four-hole permutation formula.
    origin, axis, second = (0, 0, 0), (1, 0, 0), (0, 4, 0)
    stencils = (
        (origin, axis, (4, 0, 0), (6, 0, 0)),
        (origin, axis, (3, 0, 0), (7, 0, 0)),
        (origin, axis, (5, 0, 0), second),
        (origin, (2, 0, 0), (6, 0, 0), second),
    )
    note = data("families/008/ARITHMETIC.md")
    rows = []
    for label, stencil in zip("ABCD", stencils, strict=True):
        counts = [0] * 17
        for a, b, c, d in permutations(stencil):
            counts[(sum(d) - a[0] - b[1] - c[2]) % 17] += 1
        rows.append(counts)
        totals = []
        for shift in range(17):
            total = 0
            for x, y, z in product(range(17), repeat=3):
                value = 1
                for i, j, k in stencil:
                    value *= (
                        ((x + i) % 17 == 0)
                        + ((y + j) % 17 == 0)
                        + ((z + k) % 17 == 0)
                        + ((x + y + z + i + j + k) % 17 == shift)
                    )
                total += value
            totals.append(total - counts[shift])
        require(len(set(totals)) == 1, label)
        row = " ".join(map(str, counts))
        require(f"| ${label}$ | {totals[0]:,} | {row} |" in note, label)
    require(len(set(zip(*rows[1:], strict=True))) == 17, "Shift decoding")
    require(list(zip(*rows[:2], strict=True)).count((2, 2)) == 10, "Musical ties")
    print("68 four-point sums and all 17 shift signatures match")


def check_sparse_readings() -> None:
    # Trial division supplies only the requested readings for these fixed examples.
    logs = [
        {pow(g, j, m): j % 5 for j in range(m - 1)}
        for m, g in ((11, 2), (31, 3), (41, 6))
    ]
    vectors = list(product(range(5), repeat=3))
    lines = [v for v in vectors if next((x for x in v if x), 0) == 1]
    labels = [(0, 0, 0), *lines]
    sparse = [v for v in lines if 0 in v]
    masks = {
        z: sum(1 << i for i, v in enumerate(labels) if orthogonal(z, v, 5))
        for z in sparse
    }

    # Split the 32 labels by every yes/no test. A full split needs 32 blocks.
    def separates(tests: tuple[tuple[int, ...], ...]) -> bool:
        blocks = [(1 << len(labels)) - 1]
        for z in tests:
            mask = masks[z]
            blocks = [x for b in blocks for x in (b & mask, b & ~mask) if x]
        return len(blocks) == len(labels)

    require(len(sparse) == 15, "Sparse directions")
    for size, expected in ((10, 0), (11, 12)):
        require(sum(map(separates, combinations(sparse, size))) == expected, size)
    probes = (
        [(-a, 1, 0) for a in range(1, 5)]
        + [(0, -a, 1) for a in range(1, 5)]
        + [(-a, 0, 1) for a in range(2, 5)]
    )
    lookup = {tuple(orthogonal(v, z, 5) for z in probes): v for v in labels}
    require(len(lookup) == 32, "Eleven tests separate all labels")
    rows = records("preprints/arithmetic/notes/interval-masses.csv")
    require(len({int(r["N"]) for r in rows}) == len(rows) == 14, "Interval examples")
    for row in rows:
        n = int(row["N"])
        require(1 < n < 2**50, n)
        remainder, trial = n, 2
        readings = [1] * len(probes)
        while remainder > 1:
            if trial * trial > remainder:
                trial = remainder
            if remainder % trial == 0:
                v = tuple(
                    log[trial % m] for log, m in zip(logs, (11, 31, 41), strict=True)
                )
                while remainder % trial == 0:
                    remainder //= trial
                    for i, z in enumerate(probes):
                        if orthogonal(v, z, 5):
                            readings[i] *= trial
            trial += 1

        # From here the decoder sees just n and its eleven readings.
        blocks = [n]
        for h in readings:
            refined = []
            for block in blocks:
                g = gcd(block, h)
                refined.extend(x for x in (g, block // g) if x > 1)
            blocks = refined
        recovered = [(b, lookup[tuple(h % b == 0 for h in readings)]) for b in blocks]
        masses = [prod(b for b, v in recovered if orthogonal(z, v, 5)) for z in lines]
        require(hashlib.sha256(str(masses).encode()).hexdigest() == row["sha256"], n)
    print("Sparse tests: 4,368 fixed lists checked and 14 full mass tables recovered")


def check_mean_references() -> None:
    # Use the recorded prime inputs, independently of the integer-only search.
    logs = [
        {pow(g, j, m): j % 5 for j in range(m - 1)}
        for m, g in ((11, 2), (31, 3), (41, 6))
    ]
    vectors = list(product(range(5), repeat=3))
    directions = [v for v in vectors if next((x for x in v if x), 0) == 1]
    planes = {w: [z for z in vectors if orthogonal(z, w, 5)] for w in directions}
    rows = records("preprints/arithmetic/notes/mean-batches.csv")
    require(len({r["N"] for r in rows}) == len(rows) == 140, "Mean trials")
    require(len(directions) == 31, "Projective directions")
    for r in rows:
        p, q = int(r["p"]), int(r["q"])
        require(p * q == int(r["N"]) and p < q, r["N"])
        labels = {
            prime: tuple(
                log[prime % m] for log, m in zip(logs, (11, 31, 41), strict=True)
            )
            for prime in (p, q)
        }
        masses = {
            z: prod(a for a, label in labels.items() if orthogonal(z, label, 5))
            for z in vectors
        }
        total = prod(masses.values())
        answers = []
        for w, plane in planes.items():
            restricted = prod(masses[z] for z in plane)
            line = {tuple(k * x % 5 for x in w) for k in range(1, 5)}
            target = prod(a for a, label in labels.items() if label in line)
            require(restricted**5 == total * target**100, (r["N"], w))
            answers.append((w, restricted, target))
        encoded = str((total, answers)).encode("utf-8")
        require(hashlib.sha256(encoded).hexdigest() == r["averages"], r["N"])
    print("4,340 reference mean pairs from supplied primes. Search not rerun.")


def depths(sizes: tuple[int, ...], word: tuple[int, ...]) -> set[int]:
    steps = [n for n, active in zip(sizes, word, strict=True) if active]
    return {abs(sum(shift)) for shift in product(*[(n, -n) for n in steps])}


def check_bridges() -> None:
    valid, separate = set(), set()
    for w in product((0, 1), repeat=8):
        a = depths((128, 128), w[:2])
        b = depths((130, 130), w[2:4])
        c = depths((129, 129, 129, 131), w[4:])
        law = w[0] == w[1] and w[2] == w[3] and sum(w[4:7]) % 2 == 0 and w[7] == 0
        require(bool(a & b & c) == law, w)
        if law:
            valid.add(w)
        if a & b and b & c and a & c:
            separate.add(w)
    require(len(valid) == 16 and separate == valid | {(1,) * 8}, "Joint depth")
    print("256 words, 16 joint solutions, 17 pairwise solutions, only all-E is extra")


def check_music() -> None:
    records_dir = ROOT / "experiments"
    with ZipFile(records_dir / "listen.zip") as z:
        require(
            sorted(z.namelist()) == ["intervals.wav", "listen.html"],
            "Listening archive",
        )
        for n in z.namelist():
            require(z.read(n) == (records_dir / n).read_bytes(), n)
    with wave.open(str(records_dir / "intervals.wav"), "rb") as audio:
        require(audio.getnframes() == 20 * audio.getframerate(), "Recording duration")
    text = data("experiments/listen.html")
    pattern_data = re.search(r"const patterns\s*=\s*(\[\[.*?\]\]);", text, re.DOTALL)
    require(pattern_data is not None, "Missing patterns")
    u, v = [set(x) for x in json.loads(pattern_data[1])]

    def count(
        points: set[int], offsets: tuple[int, ...], directions: tuple[int, ...] = (1,)
    ) -> int:
        return sum(
            all((x + d * y) % 24 in points for y in offsets)
            for x in points
            for d in directions
        )

    for pair in combinations(range(1, 24), 2):
        require(count(u, pair) == count(v, pair), pair)
    for chord, expected in [((0, 1, 4, 6), [2, 2]), ((0, 1, 3, 7), [1, 2])]:
        require([count(points, chord, (1, -1)) for points in (u, v)] == expected, chord)
    print("20 seconds, 253 matching offset pairs, four-note counts (2,2) and (1,2)")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run without arguments from an extracted edition.")
    verify_manifest()
    verify_catalogue()
    verify_register()
    check_bridges()
    check_music()
    check_arithmetic_package()
    check_seven_readings()
    check_mean_references()
    check_shift_stencils()
    check_sparse_readings()
