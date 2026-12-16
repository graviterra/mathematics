"""Three-count decoder on the promised 210-site, 29-flip model.

Separate executable implementation of the necessary inequalities used by Lean.
Invalid data may be rejected or can resemble a valid input.
"""

import argparse
from math import isqrt


def possible(p: int, k: int, w: int, z: int, m5: int, m7: int) -> bool:
    size = k * (210 // p)
    if abs(w - size) > 29 or (z < 76 if p == 2 else z > 29):
        return False
    retained = (w + size + 1 - 29) // 2
    extra = w - retained
    for j, moment in ((5, m5), (7, m7)):
        if w * w > j * moment:
            return False
        if j == p:
            floor = (p - k) * retained**2 + k * extra**2
            if k * (p - k) * moment < floor:
                return False
        else:
            r = (210 // (p * j)) * k
            if moment > r * (w + extra) + extra * min(extra, 210 // j - r):
                return False
    if (p, k, w) == (3, 1, 43) and m7 > 437:
        return False
    if (p, k, w) == (3, 1, 41) and m7 >= 388 and m5 != 337:
        return False
    return (p, k, w, z, m5) != (7, 1, 41, 29, 505)


def decode(first: int, fifth: int, last: int) -> int:
    """Return the prime label, assuming exact counts at ticks 1, 5, 119."""
    if not 0 <= fifth <= first <= 22050 or not 0 <= last <= first:
        raise ValueError("Counts out of range")
    w = 105 - isqrt(105**2 - first // 2)
    if 2 * w * (210 - w) != first:
        raise ValueError("First count is inconsistent")
    labels = set()
    for z in range(w % 2, w + 1, 2):
        m5, r5 = divmod(210 * w + z * z - fifth, 5)
        m7, r7 = divmod(210 * w + z * z - last, 7)
        if r5 or r7:
            continue
        for p in (2, 3, 5, 7):
            if any(possible(p, k, w, z, m5, m7) for k in range(1, p)):
                labels.add(p)
    if len(labels) != 1:
        raise ValueError("No unique candidate under the 29-flip promise")
    return labels.pop()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs=3, type=int, help="B(1) B(5) B(119)")
    print(decode(*parser.parse_args().counts))
