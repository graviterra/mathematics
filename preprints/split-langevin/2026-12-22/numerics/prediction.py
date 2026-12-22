"""Predict first-attainment times of a fair lattice walk stopped at range n.

No Brownian or Poisson simulator is used. Exact lattice risks integrate over
all paths using finite-interval exit recurrences. A separate path simulation
checks the risks with first visits, including paths which revisit an extreme.
"""

from fractions import Fraction as Q
from typing import NamedTuple

import numpy as np


class Exit(NamedTuple):
    """Moments of a walk started at 1, stopped at 0 or m. A switch hits m."""

    switch: Q
    time: Q
    square: Q
    switched_time: Q  # raw first moment restricted to the event of a switch


def exit_moments(k: int) -> Exit:
    """Verify the four Dirichlet equations after multiplying by 3m."""
    m = k + 2

    def row(x: int) -> tuple[int, int, int, int]:
        a = x * (m - x)
        return 3 * x, 3 * m * a, m * a * (m * m - 2 + a), x * (m * m - x * x)

    if row(0) != (0, 0, 0, 0) or row(m) != (3 * m, 0, 0, 0):
        raise ArithmeticError(("boundary", m))
    # Each residual is polynomial of degree at most four. Five points suffice.
    for x in range(1, min(m, 6)):
        left, center, right = row(x - 1), row(x), row(x + 1)
        p, t, _, _ = center
        rhs = 0, 6 * m, 4 * t - 6 * m, 2 * p
        if any(
            2 * b - a - c != d
            for a, b, c, d in zip(left, center, right, rhs, strict=True)
        ):
            raise ArithmeticError(("Dirichlet equation", m, x))
    return Exit(*(Q(v, 3 * m) for v in row(1)))


def predictions(n: int) -> tuple[list[Q], list[Q]]:
    """Fractions of baseline MSE saved by exact and Brownian predictors."""
    if n < 2:
        raise ValueError("Nonconstant stopping times require n >= 2")
    mean, second = Q(1), Q(1)  # range 1 is first attained after one step
    early_mean, early_second = Q(0), Q(0)
    visible_var, shortfall, shortfall_var = Q(0), Q(0), Q(0)
    for k in range(1, n):
        p, t, t2, switched = exit_moments(k)
        stay_time = (t - switched) / (1 - p)
        if stay_time != Q(2 * k + 3, 3) or switched / p - stay_time != Q(
            k * (k + 2), 3
        ):
            raise ArithmeticError(("conditional delay", k))
        # On a switch the earlier extremum was first reached at range k.
        early_mean = (1 - p) * early_mean + p * mean
        early_second = (1 - p) * early_second + p * second
        second += 2 * mean * t + t2
        mean += t
        visible_var += p * (1 - p) * Q(k * (k + 2), 3) ** 2
        # Brownian plug-in uses k² where the exact lattice weight is k(k+2).
        shortfall += p * Q(2 * k, 3)
        shortfall_var += p * (1 - p) * Q(2 * k, 3) ** 2

    exact, brownian = [], []
    # Terminal bit takes the values 1 for tau, 0 for early, Bernoulli(1/2)
    # for maximum time. Reflection gives independence from all turn indicators.
    for a in (Q(1), Q(0), Q(1, 2)):
        baseline = (
            a * second + (1 - a) * early_second - (a * mean + (1 - a) * early_mean) ** 2
        )
        bit_var = a * (1 - a)
        reduction = visible_var + bit_var * Q(n * (n + 2), 3) ** 2
        penalty = (
            shortfall_var
            + bit_var * Q(2 * n, 3) ** 2
            + (shortfall + a * Q(2 * n, 3)) ** 2
        )
        exact.append(reduction / baseline)
        brownian.append((reduction - penalty) / baseline)

    formulas = [
        Q(3 * n - 2, 9 * (n + 2)),
        Q(5 * (n + 1) * (3 * n - 2), 3 * (7 * n**2 + 5 * n - 18)),
        Q(
            5 * ((n**2 - 1) * (3 * n - 2) + 3 * n * (n + 2) ** 2),
            3 * (16 * n**3 + 34 * n**2 + n - 6),
        ),
    ]
    if exact != formulas:
        raise ArithmeticError(("closed form", n, exact, formulas))
    return exact, brownian


def decimal(values: list[Q]) -> str:
    """Render exact fractions only at the reporting stage."""
    return " ".join(f"{float(v):.8f}" for v in values)


def paths(n: int, count: int, seed: int) -> None:
    """Check both risk reductions with independent fair-bit paths, without a cutoff."""
    rng = np.random.default_rng(seed)
    walk, high, low, last_high, last_low, q1, q2 = np.zeros((7, count), dtype=np.int64)
    latest_up = np.zeros(count, dtype=bool)
    active = np.arange(count)
    step = 0
    while len(active):
        step += 1
        walk[active] += 2 * rng.integers(0, 2, size=len(active)) - 1
        up = active[walk[active] > high[active]]
        down = active[walk[active] < low[active]]
        turn = np.concatenate((up[~latest_up[up]], down[latest_up[down]]))
        k = high[turn] - low[turn]
        q1[turn] += k
        q2[turn] += k * k
        # Strict record updates preserve first attainment through all ties.
        high[up], low[down] = walk[up], walk[down]
        last_high[up], last_low[down] = step, step
        latest_up[up], latest_up[down] = True, False
        active = active[(high[active] - low[active]) < n]

    up_count = int(latest_up.sum())
    print(
        f"Walk n={n}, seed {seed}, upper {up_count}, lower {count - up_count}, longest {step}"
    )
    if not 0 < up_count < count or not np.all(high - low == n):
        raise ArithmeticError("Endpoint check failed")
    target = np.array(
        [np.maximum(last_high, last_low), np.minimum(last_high, last_low), last_high]
    )
    bit = np.array([np.ones(count), np.zeros(count), latest_up])
    exact = (q2 + 2 * q1 + bit * n * (n + 2)) / 3
    brownian = (q2 + bit * n * n) / 3
    means = np.array([n * (n + 1) / 2, n * (n - 1) / 6, n * (2 * n + 1) / 6])
    loss0 = (target - means[:, None]) ** 2
    for name, estimate, truth in zip(
        ("exact", "Brownian"), (exact, brownian), predictions(n), strict=True
    ):
        loss = (target - estimate) ** 2
        ratio = loss.mean(axis=1) / loss0.mean(axis=1)
        # Standard errors of a paired ratio use one independent draw per walk.
        residual = loss - ratio[:, None] * loss0
        se = residual.std(axis=1, ddof=1) / (count**0.5 * loss0.mean(axis=1))
        error = abs(1 - ratio - np.array(truth, dtype=float))
        if not np.all(error <= 6 * se):
            raise ArithmeticError(("risk mismatch", n, name, error, se))
        pairs = " ".join(
            f"{1 - r:.6f} ({s:.6f})" for r, s in zip(ratio, se, strict=True)
        )
        print(f"  {name:8s} {pairs}")


def main() -> None:
    """Compare reductions in MSE relative to the exact unconditional means."""
    print("Range   Lattice MSE reduction                Brownian plug-in")
    print("Fractions of baseline MSE saved for certification, earlier and maximum")
    for n in (2, 8, 16, 32, 64, 256, 1024, 4096):
        exact, brownian = predictions(n)
        print(f"{n:5d}   {decimal(exact)}     {decimal(brownian)}")
    print("Limit  ", decimal([Q(1, 3), Q(5, 7), Q(5, 8)]))
    count = 65_536
    print(
        f"NumPy {np.__version__}, {count} paths per range, paired standard errors in parentheses"
    )
    for n in (8, 16, 32, 64):
        paths(n, count, seed=58_413 + n)


if __name__ == "__main__":
    main()
