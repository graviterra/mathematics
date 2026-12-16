"""Check obstructions for first ticks of adaptive two-count strategies."""

import json
from pathlib import Path

from verify import N, require, traffic


def main() -> None:
    data = json.loads(
        Path(__file__).with_name("first.json").read_text(encoding="utf-8")
    )
    blocked: set[int] = set()
    for tick, response, cases in data:
        require(0 <= tick < N and cases, "Invalid first tick")
        first = set(range(N))
        second: set[int] = set()
        for left, right in cases:
            require(left[0] != right[0], "Two distinct primes required")
            x, y = traffic(*left), traffic(*right)
            same = {t for t in range(N) if x[t] == y[t]}
            first.intersection_update(t for t in same if x[t] == response)
            second.update(same)
        require(tick in first, f"Missing common first answer at {tick}")
        require(len(second) == N, f"Missing a second answer at {tick}")
        blocked.update(first)
    print(f"Excluded {len(blocked)} of {N} first ticks modulo {N}.")
    print("Remaining first ticks", sorted(set(range(N)) - blocked))


if __name__ == "__main__":
    main()
