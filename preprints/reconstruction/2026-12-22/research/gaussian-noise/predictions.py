"""Exact design calculations. No input data, Monte Carlo or hardware access."""
from fractions import Fraction as Q
from math import comb


def rejection_rate(n: int, threshold: int, p: Q) -> Q:
    """Exact upper tail for iid Bernoulli wins with rational success probability."""
    if not (0 <= threshold <= n and 0 <= p <= 1):
        raise ValueError("Require 0 <= threshold <= n and 0 <= p <= 1")
    a, b = p.numerator, p.denominator
    return Q(sum(comb(n, k) * a**k * (b - a) ** (n - k)
                 for k in range(threshold, n + 1)), b**n)


def tensor_rate(efficiency: Q) -> Q:
    """Ideal trines with a common net efficiency for the double click."""
    if not 0 <= efficiency <= 1:
        raise ValueError("Efficiency must be in [0,1]")
    return (efficiency + 2 * (1 - efficiency / 16)) / 3


def main() -> None:
    print("Design forecasts under iid sampling. No observations.")
    for n, cutoff, ceiling in [(400, 375, Q(5, 6)), (1500, 1416, Q(8, 9))]:
        null = ceiling + Q(1, 60)
        risk = rejection_rate(n, cutoff, null)
        if risk > Q(1, 1_000_000):
            raise ArithmeticError("Design exceeds the risk target")
        print(f"\nReject at {cutoff}/{n}. Null bound {null}.")
        print(f"Tail at the null bound   {float(risk):.12g}")
        for net in (Q(1), Q(99, 100), Q(98, 100), Q(95, 100), Q(90, 100)):
            p = tensor_rate(net)
            power = rejection_rate(n, cutoff, p)
            print(f"Net efficiency {float(net):.2f}   win rate {float(p):.6f}"
                  f"   power {float(power):.8f}")


if __name__ == "__main__":
    main()
