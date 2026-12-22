"""Check the launch papers with exact covariances and forward Gaussian innovations.

Run with Python 3.10+, NumPy and mpmath. No manuscript data files are needed.
All quantities concern the scalar free model in units of one thermostat kick.
"""

from fractions import Fraction as Q
from itertools import product

import numpy as np
from mpmath import mp, mpf
from numpy.typing import NDArray

Clock = tuple[Q, ...]
Array = NDArray[np.float64]
TRIALS, STEPS = 4096, 32768
ALPHA = 0.7
RATIOS = np.exp(np.array([-1.0, 1.0]))


def covariance_precision(a: Q, ratios: Clock, variances: Clock) -> Q:
    """Return m' (B B' + diag(e))⁻¹ m by rational Gaussian elimination."""
    n = len(ratios)
    signal = [(r + a) * a**j for j, r in enumerate(ratios)]
    # Row j has a unit coefficient for kick j and no dependence on later kicks.
    rows = [
        [(r + a) * a ** (j - 1 - k) if k < j else Q(k == j) for k in range(n)]
        for j, r in enumerate(ratios)
    ]
    system = []
    for j, row in enumerate(rows):
        cov = [
            sum((x * y for x, y in zip(row, other, strict=True)), Q(0))
            for other in rows
        ]
        cov[j] += variances[j]
        system.append([*cov, signal[j]])
    for i in range(n):
        pivot = system[i][i]
        if pivot <= 0:
            raise ArithmeticError(
                ("nonpositive covariance pivot", i, ratios, variances)
            )
        system[i] = [v / pivot for v in system[i]]
        for j in range(n):
            if i != j:
                factor = system[j][i]
                system[j] = [
                    v - factor * w for v, w in zip(system[j], system[i], strict=True)
                ]
    return sum((m * row[-1] for m, row in zip(signal, system, strict=True)), Q(0))


def compare_exact(a: Q, ratios: Clock, variances: Clock) -> None:
    """Compare the direct covariance calculation to the public scalar recursion."""
    value = Q(0)
    for r, e in zip(reversed(ratios), reversed(variances), strict=True):
        value = ((r + a) ** 2 + (r**2 + e * a**2) * value) / (1 + e + e * value)
    direct = covariance_precision(a, ratios, variances)
    if value != direct:
        raise ArithmeticError(("precision", a, ratios, variances, value, direct))


def check_covariances() -> None:
    """Use the symmetric physical variance for the two orientations of every word."""
    letters = (Q(1, 3), Q(1), Q(3))
    count = 0
    for a, t in product(
        (Q(0), Q(1, 2), Q(99, 100)), (Q(1, 10**8), Q(1, 49), Q(4, 9), Q(9))
    ):
        for n in range(1, 6):
            for rs in product(letters, repeat=n):
                # Take drift lengths (r, 1). Exchanging them divides e by r².
                es = tuple(
                    t * ((1 + a) ** 2 * (r + 1) ** 2 + (1 - a) ** 2 * (r - 1) ** 2) / 4
                    for r in rs
                )
                compare_exact(a, rs, es)
                dual = tuple(1 / r for r in rs)
                scaled = tuple(e / r**2 for r, e in zip(rs, es, strict=True))
                compare_exact(a, dual, scaled)
                count += 1
    binary = 0
    for e in (Q(7, 10), Q(5, 3), Q(13, 5)):
        for rs in product((Q(1, 2), Q(2)), repeat=7):
            compare_exact(Q(3, 4), rs, (e,) * 7)
            binary += 1
    print(
        f"Exact covariance matches {count} forward, {count} exchanged, {binary} binary"
    )


def kalman(seed: int, levels: Array) -> Array:
    """Accumulate squared standardized signal derivatives in chronological order."""
    rng = np.random.default_rng(seed)
    # The figures drew the final step first. Store the bits in 16 MiB.
    packed = np.empty((STEPS, TRIALS // 8), dtype=np.uint8)
    for row in packed:
        row[:] = np.packbits(rng.integers(0, 2, size=TRIALS))
    e = np.exp(-2 * levels[:, None])
    information = np.zeros((len(levels), TRIALS))
    variance = np.zeros_like(information)
    sensitivity = np.ones_like(information)
    for row in packed[::-1]:
        r = RATIOS[np.unpackbits(row)]
        # The current kick is shared by the new observation and velocity.
        innovation = (r + ALPHA) ** 2 * variance + 1 + e
        information += ((r + ALPHA) * sensitivity) ** 2 / innovation
        sensitivity *= (ALPHA * e - r) / innovation
        # Positive form of the conditional covariance avoids cancellation.
        variance = ((r**2 + ALPHA**2 * e) * variance + e) / innovation
    if not np.all(np.isfinite(information) & (information > 0)):
        raise ArithmeticError(("invalid information", seed))
    return information


def check_exponents() -> None:
    """Check the exponent and paired gain samples against the reported values."""
    levels = np.array([16.0, 32.0, 64.0])
    exponents = np.log(kalman(274109, levels)) / (2 * levels[:, None])
    ranks = np.arange(1, TRIALS + 1) / TRIALS
    ks = []
    for sample in exponents[::2]:
        uniform = np.clip(np.sort(sample), 0, 1)
        ks.append(max(np.max(ranks - uniform), np.max(uniform - ranks + 1 / TRIALS)))
    medians = np.median(exponents[::2], axis=1)
    gain = 2 * exponents[2] - exponents[1]
    counts = [np.sum(gain < 0.05), np.sum(gain > 0.95)]
    np.testing.assert_allclose(ks, [0.02766, 0.01628], atol=5e-6, rtol=0)
    np.testing.assert_allclose(medians, [0.510, 0.512], atol=5e-4, rtol=0)
    np.testing.assert_equal(counts, [1098, 1105])
    print(
        f"Kalman 274109   KS {ks[0]:.5f} {ks[1]:.5f}, medians {medians[0]:.3f} {medians[1]:.3f}"
    )
    print(f"Paired gain tails {counts[0]} {counts[1]} of {TRIALS}")


def check_halving() -> None:
    """Generate both amplitudes at every level on one set of common clocks."""
    levels = 16 * np.exp2(np.arange(5) / 2)
    values = kalman(891163, np.concatenate((levels, levels + np.log(2))))
    base, halved = np.split(values, 2)
    ratios = halved / base
    if np.min(ratios) < 1 - 1e-10 or np.max(ratios) > 4 + 1e-10:
        raise ArithmeticError("halving ratio out of bounds")
    high = ratios > 2
    counts = high.sum(axis=1)
    adjacent = (high[1:] != high[:-1]).sum(axis=1)
    double = (high[2:] != high[:-2]).sum(axis=1)
    np.testing.assert_array_equal(counts, [2005, 1999, 2026, 2036, 2039])
    np.testing.assert_array_equal(adjacent, [1064, 1019, 984, 1075])
    np.testing.assert_array_equal(double, [1597, 1507, 1545])
    blocks = np.diff(np.log(base), axis=0) / np.diff(levels)[:, None] - 1
    products = np.prod(blocks, axis=0)
    mean, se = products.mean(), products.std(ddof=1) / np.sqrt(TRIALS)
    np.testing.assert_allclose([mean, se], [0.26233662, 0.00887991], atol=5e-9, rtol=0)
    print("Kalman 891163   high", counts, "adjacent", adjacent, "double", double)
    print(
        f"Four-block mean {mean:.8f}, SE {se:.8f}, nearest ratio to 2 differs by {np.min(abs(ratios - 2)):.6g}"
    )


def check_time_variance() -> None:
    """Subtract the missing conditional time variance from scaled path information."""
    # Each conditional exponential contributes 4 x⁴ / (x² + π²k²)².
    # Integrate against the mean switch measure x / sinh²(x) dx.
    modes = 4096
    z, w = np.polynomial.legendre.leggauss(240)
    x = 20 * (z + 1)
    k = np.pi * np.arange(1, modes + 1)
    terms = 1 / (x[:, None] ** 2 + k[None, :] ** 2) ** 2
    loss = 4 * x**5 / np.sinh(x) ** 2 * terms.sum(axis=1)
    truncated = 1.5 - 20 * np.dot(w, loss)
    # The series tail is bounded by 10 ζ(5)/(π⁴ modes³). The separate
    # tolerance also allows quadrature and rounding error on [0,40].
    with mp.workdps(110):
        target = mp.zeta(3) + mpf(1) / 6
        tail = 10 * mp.zeta(5) / (mp.pi**4 * modes**3)
        if not abs(truncated - float(target)) < float(tail) + 1e-13:
            raise ArithmeticError("truncated conditional variance")

        def integrand(x: mpf) -> mpf:
            # Differentiate the partial fraction expansion for coth to sum k.
            h = 1 / mp.sinh(x) ** 2
            return x * h * (x * mp.coth(x) + x**2 * h - 2)

        grid = [mpf("1e-23"), mpf("0.1"), 1, 4, 12, 36, 100]
        complete = mpf("1.5") - mp.quad(integrand, grid)
        if not abs(complete - target) < mpf("1e-65"):
            raise ArithmeticError("conditional variance integral")
        print(f"Scaled Fisher information, {modes} modes {truncated:.12f}")
        print("Summed conditional time variance route", mp.nstr(complete, 44))


if __name__ == "__main__":
    print(f"NumPy {np.__version__}, {TRIALS} clocks of {STEPS} steps")
    check_covariances()
    check_exponents()
    check_halving()
    check_time_variance()
