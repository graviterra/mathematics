"""Ten-height obstruction on one tetrahedron of body corners."""

from collections import Counter
from itertools import combinations, product


def possible_pair(p, q):
    # The height of their midpoint, expressed in barycentric coordinates
    # of total mass two on the axial triangle.
    z = tuple(a + b for a, b in zip(p, q))
    if sum(c > 0 for c in z) < 2:
        return False
    # Average that midpoint with the height (0,0) over the opposite axis.
    # If x/2 <= -1 and (y-x)/2 >= 2, the old (-1,1) is hidden.
    x, y = z[1:]
    return not (min(x, y) <= -2 and abs(x - y) >= 4)


def line(p, q, r):
    return (q[1] - p[1]) * (r[2] - p[2]) == (q[2] - p[2]) * (r[1] - p[1])


def compatible(heights):
    # Vertices joined by a forbidden pair must occupy the same corner.
    left = set(heights)
    while left:
        component = {left.pop()}
        while True:
            new = {v for v in left if any(not possible_pair(v, w) for w in component)}
            if not new:
                break
            component |= new
            left -= new
        if len(component) > 4 or any(
            line(*triple) for triple in combinations(component, 3)
        ):
            return False
    return True


def main():
    heights = [v for v in product(range(4), range(-1, 3), range(-1, 3)) if sum(v) == 1]
    assert len(heights) == 10 and all(not possible_pair(v, v) for v in heights)
    count = Counter()
    for n in range(11):
        for selection in combinations(heights, n):
            if compatible(selection):
                count[n] += 1
    print("sets surviving necessary conditions by size", [count[n] for n in range(11)])
    print("height bound on one tetrahedron", max(count))
    assert max(count) == 5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
