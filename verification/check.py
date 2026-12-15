"""Read-only, offline checks for the Graviterra Mathematics review edition."""

import csv
import hashlib
import io
import json
import os
import re
import sys
import wave
from itertools import combinations, product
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
        "verification/check.py",
        "catalogue/questions.csv",
        "preprints/library.csv",
        "formalizations/manifest.json",
        "experiments/listen.zip",
    }
    require(needed <= seen, "Incomplete edition manifest")
    present = set()
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = [
            d
            for d in dirs
            if d not in {".git", ".ruff_cache", ".lake", ".venv", "__pycache__", "tmp", "output"}
        ]
        for filename in files:
            rel = (Path(directory) / filename).relative_to(ROOT).as_posix()
            if rel != "verification/SHA256SUMS" and filename != ".DS_Store":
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
    require(
        [x["id"] for x in families] == [f"{i:03}" for i in range(1, 20)],
        "Family coverage",
    )
    references = 0
    for family in families:
        guide = data(family["guide"])
        require(guide.startswith("# " + family["id"]), family["id"])
        if int(family["id"]) >= 12:
            entry = family["entry"]
            revision = family["stereolib_commit"]
            require(re.fullmatch(r"[0-9a-f]{40}", revision) is not None, revision)
            for path in (family["study"], family["package"], entry["file"]):
                require(f"/{revision}/{path})" in guide, path)
            require(re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) is not None, entry)
            references += entry["assertions"]
        for decl in family["declarations"]:
            if decl["edition"] == "local":
                require(digest(ROOT / decl["file"]) == decl["sha256"], decl["file"])
                line = data(decl["file"]).splitlines()[decl["line"] - 1]
                require(
                    line.startswith("theorem ")
                    and decl["name"].endswith("." + line.split()[1]),
                    line,
                )
    entries = records("formalizations/endpoints.csv")
    for part, expected in (("cages", 38), ("geometry", 50), ("empty-simplices", 30)):
        items = [r for r in entries if r["record"] == part]
        require(len({r["line"] for r in items}) == len(items) == expected, part)
        for entry in items:
            line = data("formalizations/" + entry["entry_file"]).splitlines()[
                int(entry["line"]) - 1
            ]
            require(line == "assert_kernel_only " + entry["name_as_written"], line)
    print(
        f"{len(families)} guides, 38 + 50 + 30 local entry checks and "
        f"{references} checks indexed from remote entry files. No compiler invoked."
    )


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
