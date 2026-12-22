"""Finite checks and vector figure for the launch transition."""
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
ALPHA = 0.7
SEED = 274109
TRIALS = 4096
STEPS = 32768


def update(r, a, e, tail):
    """Conditional information in units of one thermostat kick."""
    return ((r+a)**2 + (r**2 + e*a**2)*tail) / (1+e+e*tail)


def precision(ratios, eps):
    value = 0.
    for r in reversed(ratios):
        value = update(r, ALPHA, eps**2, value)
    return value


def direct(ratios, eps):
    """Independent forward sensitivities for free motion with a+b=1."""
    n = len(ratios)
    basis = np.eye(2*n + 1)
    position = np.zeros(2*n + 1)
    velocity = basis[0]
    saved = []
    for k, r in enumerate(ratios):
        b = 1/(1+r)
        outgoing = ALPHA*velocity + basis[1+2*k]
        position = position + b*(r*velocity + outgoing + eps*basis[2+2*k])
        velocity = outgoing
        saved.append(position)
    matrix = np.array(saved)
    shift = np.linalg.lstsq(matrix[:, 1:], matrix[:, 0], rcond=None)[0]
    return shift @ shift


def closed(r, eps, n):
    a, h = 1+eps**2, r**2+(eps*ALPHA)**2
    d, g = a-h, (r+ALPHA)**2
    disc = np.hypot(d, 2*eps*(r+ALPHA))
    if disc == 0:
        return n*g
    v = 2*disc/(a+h+disc)
    if v < 0.5:
        log_z = n*np.log1p(-v)
        one_minus_z = -np.expm1(log_z)
        z = np.exp(log_z)
    else:
        z = ((a+h-disc)/(a+h+disc))**n
        one_minus_z = 1-z
    # Rationalize on the expanding side.
    denom = d+disc if d >= 0 else 4*(eps**2)*g/(disc-d)
    return 2*g*one_minus_z/(denom+(disc-d)*z)


def checks():
    rng = np.random.default_rng(SEED+1)
    direct_errors, formula_errors = [], []
    for n in (1, 2, 5, 11, 24):
        for eps in (0., np.exp(-64.), 0.003, 0.2, 1.):
            for r in (0.7, 1., 1.22, None):
                ratios = np.exp(rng.uniform(-0.8, 0.8, n)) if r is None else np.full(n, r)
                value = precision(ratios, eps)
                direct_errors.append(abs(direct(ratios, eps)/value-1))
                if r is not None:
                    formula_errors.append(abs(closed(r, eps, n)/value-1))
    for eps in (0., np.exp(-64.)):
        value = precision([1.22]*100, eps)
        formula_errors.append(abs(closed(1.22, eps, 100)/value-1))
    print(f"Direct checks {len(direct_errors)}, max relative error {max(direct_errors):.3g}")
    print(f"Closed form {len(formula_errors)}, max relative error {max(formula_errors):.3g}")
    np.testing.assert_array_less(direct_errors + formula_errors, 1.e-9)
    # Compare every binary clock of length at most ten to prefix extrema.
    for n in range(1, 11):
        steps = 2*((np.arange(2**n)[:, None] >> np.arange(n)) & 1)-1
        walks = np.column_stack((np.zeros(len(steps)), steps[:, :-1].cumsum(axis=1)))
        for level in (1, 2, 4):
            running_min = np.minimum.accumulate(walks, axis=1)
            barrier = np.minimum(walks, level+running_min).max(axis=1)
            value = np.zeros(len(steps))
            walk = np.full(len(steps), -np.inf)  # log of the empty barrier
            for inc in steps.T[::-1]:
                value = update(np.exp(inc), ALPHA, np.exp(-2*level), value)
                walk = np.maximum(0, inc + np.minimum(level, walk))
            # Including S_0 in the minimum clips the answer at L.
            np.testing.assert_array_equal(np.minimum(level, walk), barrier)
            for threshold in range(1, level+1):
                hit = np.any((walks >= threshold) & (running_min >= threshold-level), axis=1)
                np.testing.assert_array_equal(hit, walk >= threshold)
            np.testing.assert_array_less(np.abs(np.log(value)/2 - walk), np.log(12*n)/2 + 1.e-12)
    print("Binary clocks 2046, three levels each. Barrier, first exit and comparison passed.")


def sample():
    """Clock randomness only. Reversing an iid array preserves its law."""
    rng = np.random.default_rng(SEED)
    levels = np.array([16., 32., 64.])[:, None]
    variances = np.exp(-2*levels)
    values = np.zeros((len(levels), TRIALS))
    choices = np.exp(np.array([-1., 1.]))
    for _ in range(STEPS):
        ratios = choices[rng.integers(0, 2, size=TRIALS)]
        values = update(ratios, ALPHA, variances, values)
    return levels[:, 0], np.log(values)/(2*levels)


def plot():
    teal, rust, ink = "#006D67", "#B44720", "#17354A"
    plt.rcParams.update({"font.size": 9, "text.color": ink, "axes.labelcolor": ink,
                         "xtick.color": ink, "ytick.color": ink, "axes.spines.top": False,
                         "axes.spines.right": False, "pdf.fonttype": 42})
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.1, 2.85), layout="constrained")
    x = np.linspace(-5, 5, 501)
    for v, color in [(0., teal), (1., ink), (3., rust)]:
        length = np.hypot(x, v)
        term = np.divide(length, np.tanh(length), out=np.ones_like(length), where=length > 0)
        left.semilogy(x, 1/(term-x), color=color, lw=1.6, label=rf"$z={v:.0f}$")
    left.axvline(0, color="#9BAEB4", lw=.75, ls="--")
    left.set(xlabel=r"timing offset  $u=N(r-1)$", ylabel="scaled precision")
    left.set_title("A   Constant timing", loc="left", fontweight="bold", fontsize=10)
    left.legend(frameon=False, loc="upper left", fontsize=8)
    levels, samples = sample()
    right.plot([0, 1], [0, 1], "--", color=ink, lw=1, label="uniform limit")
    y = np.arange(1, TRIALS+1)/TRIALS
    print(f"Seed {SEED}, {TRIALS} schedules, {STEPS} steps, alpha {ALPHA}")
    for level, draws, color in zip(levels[::2], samples[::2], [rust, teal], strict=True):
        ordered = np.sort(draws)
        uniform = np.clip(ordered, 0, 1)
        ks = max(np.max(y-uniform), np.max(uniform-y+1/TRIALS))
        print(f"L={level:.0f}  quantiles 10/50/90 {np.quantile(draws, [.1, .5, .9])}  KS={ks:.5f}")
        right.step(ordered, y, where="post", color=color, lw=1.3, label=rf"$L={level:.0f}$")
    right.set(xlabel=r"precision exponent  $\log J_N/(2L)$", ylabel="fraction at or below")
    right.set_title("B   Random timing", loc="left", fontweight="bold", fontsize=10)
    right.legend(loc="upper left", frameon=False, fontsize=8)
    for axes in left, right:
        axes.grid(axis="y", color="#DBE3E5", lw=.5)
        axes.set_axisbelow(True)
    fig.savefig(HERE/"transition.pdf", metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)
    # Retain the pairing. Redrawing the clocks at each amplitude changes the law.
    x, y = samples[1:]
    gain = 2*y-x
    np.testing.assert_array_less(-1.e-12, gain)
    np.testing.assert_array_less(gain, 1+1.e-12)
    print("Gain fractions below 0.05 and above 0.95", np.mean(gain < .05), np.mean(gain > .95))
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.1, 2.95), layout="constrained")
    left.scatter(x, y, color=teal, alpha=.32, s=2.3, linewidths=0, rasterized=True)
    left.plot([0, 1], [0, .5], color=rust, lw=1.2)
    left.plot([0, 1], [.5, 1], color=rust, lw=1.2)
    left.set(xlabel=r"first exponent  $U_N(32)$", ylabel=r"second exponent  $U_N(64)$")
    left.set_title("A   Same clock, weaker noise", loc="left", fontweight="bold", fontsize=10)
    right.plot([0, 0, 1, 1], [0, .25, .75, 1], color=rust, lw=1.5, label="limit with atoms")
    right.step(np.sort(gain), np.arange(1, TRIALS+1)/TRIALS, where="post", color=teal,
               lw=1.2, label="finite schedules")
    right.set(xlabel="normalized log gain", ylabel="fraction at or below")
    right.set_title("B   Distribution of the gain", loc="left", fontweight="bold", fontsize=10)
    right.legend(frameon=False, loc="upper left", fontsize=8)
    fig.savefig(HERE/"paired.pdf", dpi=350, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    print("NumPy", np.__version__, "Matplotlib", matplotlib.__version__)
    checks()
    plot()
