"""Response of launch precision to halving the displacement noise on fixed clocks."""

from pathlib import Path

import numpy as np
from numpy.typing import NDArray

import reproduce as rep
from matplotlib import pyplot as plt

SEED = 891163
LEVELS = 16.0 * np.exp2(np.arange(5) / 2)
GRID = np.linspace(16.0, 64.0, 385)
EXAMPLES = 4
TEAL, RUST, INK = "#006D67", "#B44720", "#17354A"
Array = NDArray[np.float64]


def _variances(levels: Array) -> Array:
    """The two amplitudes are exp(-s) and exp(-s)/2."""
    base = np.exp(-2 * levels[:, None])
    return np.stack([base, base / 4])


def _ratio(values: Array) -> Array:
    ratio = values[1] / values[0]
    np.testing.assert_array_less(1 - 1e-12, ratio)
    np.testing.assert_array_less(ratio, 4 + 1e-12)
    return ratio


def sample() -> tuple[Array, Array, Array]:
    """Visit each iid schedule backwards and reuse it for all noise amplitudes."""
    rng = np.random.default_rng(SEED)
    choices = np.exp(np.array([-1.0, 1.0]))
    variances, fine_variances = _variances(LEVELS), _variances(GRID)
    values = np.zeros((2, len(LEVELS), rep.TRIALS))
    fine = np.zeros((2, len(GRID), EXAMPLES))
    for _ in range(rep.STEPS):
        clocks = choices[rng.integers(0, 2, size=rep.TRIALS)]
        values = rep.update(clocks, rep.ALPHA, variances, values)
        fine = rep.update(clocks[:EXAMPLES], rep.ALPHA, fine_variances, fine)
    # Check that the illustrative curves match the paired sample at 16, 32, 64.
    np.testing.assert_allclose(
        fine[:, np.searchsorted(GRID, LEVELS[::2])], values[:, ::2, :EXAMPLES], rtol=1e-12
    )
    return values[0], _ratio(values), _ratio(fine)


def report(precision: Array, ratios: Array) -> None:
    """Evaluate flips and a joint moment using the clock as the sampling unit."""
    print("NumPy", np.__version__, "Matplotlib", rep.matplotlib.__version__)
    print(f"Seed {SEED}, {rep.TRIALS} schedules, {rep.STEPS} steps, alpha {rep.ALPHA}")
    high = ratios > 2
    print("Levels", LEVELS)
    print("Halving ratio range", ratios.min(), ratios.max())
    print("Fraction above 2", high.mean(axis=1))
    print("Adjacent flips (limit 1/4)", (high[:-1] != high[1:]).mean(axis=1))
    print("Double-level flips (limit 3/8)", (high[:-2] != high[2:]).mean(axis=1))
    # Centered block slopes of half log precision, rescaled to [-1, 1].
    blocks = np.diff(np.log(precision), axis=0) / np.diff(LEVELS[:, None], axis=0) - 1
    products = np.prod(blocks, axis=0)
    se = products.std(ddof=1) / np.sqrt(rep.TRIALS)
    q = np.sqrt(2.0)
    target = ((1 + q + q**2) / (3 * q**3)) ** 2
    print(f"Four-block mean {products.mean():.8f}, SE {se:.8f}, limit {target:.8f}")


def plot(ratios: Array, curves: Array) -> None:
    """Compare individual schedules and the empirical response distribution."""
    plt.rcParams.update({
        "font.size": 9, "text.color": INK, "axes.labelcolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.spines.top": False,
        "axes.spines.right": False, "pdf.fonttype": 42,
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.1, 2.8), layout="constrained")
    for i, (draw, color, style) in enumerate(zip(
        curves.T, [TEAL, RUST, INK, "#8460A5"], ["-", "--", "-.", ":"], strict=True
    )):
        left.plot(GRID, draw, color=color, lw=1.6, ls=style, label=f"clock {i + 1}")
    left.set(xlabel=r"noise level  $s=\log(1/\epsilon)$", ylabel="precision ratio",
             xticks=np.arange(16, 65, 8), yticks=[1, 2, 3, 4])
    left.set_title("A   Halving the noise", loc="left", fontweight="bold", fontsize=10)
    left.legend(frameon=False, loc="best", fontsize=8)
    low, high = 0.75, 4.25
    fractions = np.arange(rep.TRIALS + 1) / rep.TRIALS
    for level, draws, color in zip(LEVELS[::4], ratios[::4], [RUST, TEAL], strict=True):
        right.step(np.r_[low, np.sort(draws), high], np.r_[fractions, 1.0],
                   where="post", color=color, lw=1.5, label=rf"$s={level:.0f}$")
    right.plot([low, 1, 1, 4, 4, high], [0, 0, 0.5, 0.5, 1, 1], "--",
               color=INK, lw=1.1, label="limit")
    right.set(xlabel="precision ratio", ylabel="fraction at or below", xticks=[1, 2, 3, 4])
    right.set_title("B   Across schedules", loc="left", fontweight="bold", fontsize=10)
    right.legend(frameon=False, loc="upper center", fontsize=8)
    for ax in (left, right):
        ax.grid(axis="y", color="#DBE3E5", lw=0.5)
        ax.set_axisbelow(True)
    fig.savefig(Path(__file__).with_suffix(".pdf"), metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    base_precision, responses, examples = sample()
    report(base_precision, responses)
    plot(responses, examples)
