"""Reproduce the odd four-cube bound. Python 3.10+, GCC, assertions enabled."""

import subprocess
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_doubles import LINKS, SITES, passes_links
from check_heights import audit, check
from cycle_bounds import CYCLES, bits, caps

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
AXIS = 255 << 32


def group():
    for signs in product([1, -1], repeat=4):
        for perm in permutations(range(4)):
            image = tuple(
                1
                << SITES.index(
                    tuple(v[i] * z for i, z in zip(perm, signs, strict=True))
                )
                for v in SITES
            )
            assert set(image) == {1 << i for i in range(40)}
            yield image


GROUP = tuple(group())
assert len(set(GROUP)) == 384


def move(x, perm):
    return sum(perm[t.bit_length() - 1] for t in bits(x))


@lru_cache(None)
def stabilizer(a, b):
    return [p for p in GROUP if move(a, p) == a and move(b, p) == b]


def representatives(rows):
    for d, s in sorted(rows):
        if (d, s) not in rows:
            continue
        assert passes_links(d, s)
        subgroup = stabilizer(d & AXIS, s & AXIS)
        orbit = {(move(d, p), move(s, p)) for p in subgroup}
        assert orbit <= rows
        rows.difference_update(orbit)
        yield d, s
    assert not rows


def tables():
    lines = [row[:12] for row in LINKS]
    lines.append(CYCLES)
    for q in range(3):
        lines.append((len(caps(q)), *caps(q)))
    return "".join(" ".join(map(str, line)) + "\n" for line in lines)


def screen(binary, k, data, target=43):
    result = subprocess.run(
        [str(binary), str(k), str(target)],
        input=data,
        text=True,
        capture_output=True,
        check=True,
        timeout=120,
    )
    rows = set()
    for line in result.stdout.splitlines():
        d, s = (int(x, 16) for x in line.split())
        assert d.bit_count() == k and not d & s and 2 * k + s.bit_count() == target
        assert 0 <= d < 2**40 and 0 <= s < 2**40
        assert (d, s) not in rows
        rows.add((d, s))
    assert len(rows) == int(result.stderr.splitlines()[-1].split()[-1])
    return rows


def compile_screen(folder):
    binary = folder / "enumerate"
    subprocess.run(
        [
            "gcc",
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-O3",
            "-march=native",
            str(HERE / "enumerate.c"),
            "-o",
            str(binary),
        ],
        check=True,
        timeout=60,
    )
    return binary


def run(folder):
    binary = compile_screen(folder)
    data = tables()
    total = raw = 0
    for k in range(21, 2, -1):
        rows = screen(binary, k, data)
        print("doubles", k, "axis profiles normalized", len(rows), flush=True)
        raw += len(rows)
        if not rows:
            continue
        target = folder / f"orbit-{k}"
        with target.open("w") as out:
            for d, s in representatives(rows):
                print(f"{d:010x} {s:010x}", file=out)
        total += audit(target)
    assert (raw, total) == (643907, 22315)
    print("No 43-label lift among", raw, "masks in", total, "orbits")
    d, s = 0x7F0A0AA0A0, 0x00B0B00B0B
    assert passes_links(d, s) and check(d, s)
    print("42-label positive control survived")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        run(Path(folder))
