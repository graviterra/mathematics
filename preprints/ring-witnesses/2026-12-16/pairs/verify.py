"""Verify every two-tick obstruction using the launch rule. Python 3.10+."""

import json
from itertools import combinations_with_replacement
from pathlib import Path

from decode import decode

N = 210
MASK = (1 << N) - 1


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def traffic(p: int, k: int, flips: list[int]) -> list[int]:
    """Start at the k-residue pulse, then flip exactly the listed sites."""
    require(type(p) is int and p in (2, 3, 5, 7), "Invalid prime")
    require(type(k) is int and 0 < k < p, "Constant or invalid block")
    require(
        isinstance(flips, list) and len(set(flips)) == len(flips) <= 29, "Invalid flips"
    )
    require(all(type(i) is int and 0 <= i < N for i in flips), "Site out of range")
    word = sum(1 << i for i in range(N) if i % p < k)
    word ^= sum(1 << i for i in flips)
    # Bit a of contrast[d] is 1 exactly when w(a) differs from w(a + d).
    contrast = [word ^ (((word >> d) | (word << (N - d))) & MASK) for d in range(N)]
    # Each contributing bit corresponds to one ordered launch (a, a+d).
    return [
        sum((bits & contrast[t * d % N]).bit_count() for d, bits in enumerate(contrast))
        for t in range(N)
    ]


def main() -> None:
    cases = json.loads(
        Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8")
    )
    missing = set(combinations_with_replacement(range(N), 2))
    total = len(missing)
    for index, (left, right) in enumerate(cases, 1):
        require(left[0] != right[0], f"Equal labels in pair {index}")
        x, y = traffic(*left), traffic(*right)
        for profile, source in ((x, left), (y, right)):
            label = decode(profile[1], profile[5], profile[119])
            require(label == source[0], f"Decoder mismatch at pair {index}")
        same = [t for t in range(N) if x[t] == y[t]]
        require(not {1, 5, 119}.issubset(same), f"Triple collision in pair {index}")
        missing.difference_update(combinations_with_replacement(same, 2))
        if 5 in same and 119 in same:
            print(f"Pair {index} matches at 5 and 119 with counts {x[5]} and {x[119]}")
    require(
        not missing,
        f"Missing {len(missing)} tick pairs, including {sorted(missing)[:3]}",
    )
    print(
        f"{len(cases)} witness pairs rule out all {total} fixed tick pairs modulo {N}."
    )


if __name__ == "__main__":
    main()
