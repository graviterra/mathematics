"""Remaining trapezoids for an overrun by ten or more, using integers only."""
from itertools import combinations, permutations, product


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def trapezoid(points):
    for p in permutations(points):
        edges = [(p[i][0]-p[i-1][0], p[i][1]-p[i-1][1]) for i in range(4)]
        if all(cross(edges[i-1], edges[i]) > 0 for i in range(4)):
            if cross(edges[0], edges[2]) == 0:
                return True
    return False


def canonical(points):
    return min(tuple(sorted((2-j[i] if b else j[i], 2-j[1-i] if c else j[1-i])
                            for j in points))
               for i, b, c in product((0, 1), repeat=3))


def main():
    square = set()
    for a in combinations(product(range(3), repeat=2), 4):
        if all(min(col) == 0 and max(col) == 2 for col in zip(*a)) and trapezoid(a):
            square.add(canonical(a))
    print("Opposite a square, before the two-column test")
    for a in sorted(square):
        print(a)
    print("Opposite a trapezoid with lengths 1 and 2")
    triangle = [(u, v) for u in (1, 2) for v in range(u+1)]
    for tail in combinations(triangle, 3):
        a = ((0, 0),) + tail
        if trapezoid(a):
            print(a)


if __name__ == "__main__":
    main()
