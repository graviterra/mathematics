"""Reproduce the polynomial factorizations in Section 3 from the marked sets."""
from math import comb, factorial, gcd


def histogram(x, y, n):
    result = [0] * (n + 1)
    for d in range(n):
        if gcd(n, d) != 1:
            continue
        for a in range(n):
            matches = sum((i in x) == ((a + d * i) % n in y) for i in range(n))
            result[matches] += 1
            result[n - matches] += 1
    return result


def check(n, x, y, scale, order):
    hxx, hyy, hxy, hyx = (histogram(a, b, n) for a, b in [(x, x), (y, y), (x, y), (y, x)])
    gap = [a + b - c - d for a, b, c, d in zip(hxx, hyy, hxy, hyx)]
    # Coefficients in ascending powers of z from scale*(z-1)^order*(z+1)^(n-order).
    expected = [0] * (n + 1)
    for i in range(order + 1):
        for j in range(n - order + 1):
            expected[i + j] += scale * (-1)**(order - i) * comb(order, i) * comb(n - order, j)
    assert gap == expected
    contrasts = [sum(c * j**k for j, c in enumerate(gap)) for k in range(order + 1)]
    assert contrasts == [0] * order + [scale * factorial(order) * 2**(n - order)]
    print(f"n={n}  coefficients={gap}  contrasts={contrasts}")


if __name__ == "__main__":
    check(7, {0, 1, 2}, {0, 1, 3}, 5, 4)
    check(11, {0, 1, 2, 3, 6}, {0, 1, 2, 3, 7}, 3, 6)
