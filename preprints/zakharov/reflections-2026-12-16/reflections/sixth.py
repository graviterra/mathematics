"""Prices for the conditional one-sixth argument, scaled by 4M."""
from collections import Counter

from exterior_prices import prices


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = set(prices())
    for m in range(8, 33):
        # z2 and y2 are twice the slope and intercept of the pair tangent.
        z2 = 13 if m == 8 else 14
        y2 = 7*z2 - 42
        assert all(s*(s-1) >= z2*s-y2 for s in range(122))
        costs = Counter()
        for name, c, t, h, wv in rows:
            if m == 8 and (c, t, h, wv) == (5, 12, 0, -6):
                continue
            b = max(0, t-c, 2*t-3*c)
            costs[2*m*(y2*c-z2*t+2*b-2*h) + 12*(2*m-1)*wv] += 1
        margin = m*min(costs) + 2*m*(121*z2-32*y2-384)
        assert margin > 0
        print("M", m, "least scaled contribution", min(costs), "scaled margin", margin)


if __name__ == "__main__":
    main()
