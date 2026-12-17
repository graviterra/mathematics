"""Enumerate all possible populations at equality. Run from odd/."""

from pathlib import Path
from tempfile import TemporaryDirectory

from check_heights import check
from project import compile_screen, representatives, screen, tables

SURVIVORS = {
    (0x7F0A0AA0A0, 0x00B0B00B0B),
    (0x3F00000000, 0xC0BFBFFDFD),
    (0x3F00000000, 0xC09F9FFFFF),
}


def run(folder):
    binary = compile_screen(folder)
    data = tables()
    masks = raw = 0
    found = set()
    for k in range(21, 1, -1):
        rows = screen(binary, k, data, target=42)
        count = len(rows)
        raw += count
        reps = list(representatives(rows))
        masks += len(reps)
        for d, s in reps:
            if check(d, s):
                print(f"unexcluded {d:010x} {s:010x}", flush=True)
                found.add((d, s))
        print("doubles", k, "before", count, "after", len(reps), flush=True)
    print("Masks", raw, "orbits", masks, "remaining", len(found))
    assert (raw, masks) == (4762118, 224229)
    assert found == SURVIVORS


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        run(Path(folder))

