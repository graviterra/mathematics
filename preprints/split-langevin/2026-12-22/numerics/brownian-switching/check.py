"""Finite checks and figures for Brownian switching in split dynamics."""
from itertools import product
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
ALPHA = 0.7
D = (1 - ALPHA**2) / 2
SEED = 481205
COUNT = 4096
TEAL, RUST, INK = "#006D67", "#B44720", "#17354A"


def weight(r):
    return (1 + ALPHA**2) * (1 + r*r) / 2 + 2*ALPHA*r


def extend(state, r, e):
    # Multiply on the right, normalizing the lower right entry to one.
    a, b, c = state
    u, w, z, h = r*r + e*ALPHA**2, (r + ALPHA)**2, e, 1 + e
    v = c*w + h
    return (a*u + b*z)/v, (a*w + b*h)/v, (c*u + z)/v


def direct(ratios, variance):
    n = len(ratios)
    basis = np.eye(2*n+1)
    velocity = basis[0]
    position = np.zeros(2*n+1)
    rows = []
    for j, (r, e) in enumerate(zip(ratios, variance, strict=True)):
        new = ALPHA*velocity + basis[2*j+1]
        position = position + (r*velocity + new + np.sqrt(e)*basis[2*j+2])/(1+r)
        rows.append(position)
        velocity = new
    saved = np.array(rows)
    shift = np.linalg.lstsq(saved[:, 1:], saved[:, 0], rcond=None)[0]
    return shift @ shift


def test_products():
    checks, worst, independent = 0, 0., []
    for n in range(1, 8):
        for clock in product((0.4, 1., 2.5), repeat=n):
            r = np.array(clock)
            for t in (1.e-4, 0.1, 1., 10.):
                x, y, prod = 0., 0., 1.
                fwd = (1., 0., 0.)
                for z in reversed(clock):
                    e = t*weight(z)
                    prod *= (z-ALPHA*e)**2/((1+e+e*x)*(z*z+e+e*y))
                    x = ((z+ALPHA)**2 + (z*z+e*ALPHA**2)*x)/(1+e+e*x)
                    y = ((1+z*ALPHA)**2 + (1+e*ALPHA**2)*y)/(z*z+e+e*y)
                for z in clock:
                    fwd = extend(fwd, z, t*weight(z))
                worst = max(worst, abs(1+t*D**2-t*(x+D)*(y+D)-prod))
                q = max(ALPHA**2, 1/(1+t/2))
                if not (0 <= prod <= q**n + 1.e-12 and abs(fwd[1]/x-1) < 1.e-11):
                    raise AssertionError("gap bound or forward check failed")
                checks += 1
                if n <= 3:
                    independent.extend((abs(direct(r, t*weight(r))/x-1),
                                        abs(direct(1/r, t*weight(1/r))/y-1)))
    np.testing.assert_array_less([worst, max(independent)], 1.e-10)
    print(f"Product checks {checks}, max scaled residual {worst:.3g}")
    print(f"Direct forward checks {len(independent)}, max relative error {max(independent):.3g}")


def prefixes(level):
    # Replay twice to avoid retaining a time-by-schedule table.
    rng = np.random.default_rng(SEED)
    choices = np.exp(np.array([-1., 1.]))
    t = np.exp(-2.*level)
    variances = t * weight(choices)
    plus = minus = (1., 0., 0.)
    for n in range(1, 12*level**2+1):
        bit = rng.integers(0, 2, size=COUNT)
        plus = extend(plus, choices[bit], variances[bit])
        minus = extend(minus, choices[1-bit], variances[1-bit])
        j, k = plus[1], minus[1]
        certificate = (j+D)*(k+D)*t/(1+t*D*D)
        upper = (j+D)/np.minimum(certificate, 1)-D
        yield n, j, upper


def depth(level):
    hit = np.zeros(COUNT, dtype=int)
    for end, last, upper in prefixes(level):
        hit[(hit == 0) & (last >= .9*upper)] = end
        if np.min(last/upper) > 1-1.e-10:
            break
    else:
        raise AssertionError("increase stream cap to certify all clocks")
    limits = np.stack((last, upper, last, upper))*np.array([.5, .5, .9, .9])[:, None]
    times = np.zeros_like(limits, dtype=int)
    for n, j, _ in prefixes(level):
        times[(times == 0) & (j >= limits)] = n
        if n == end:
            break
    if times.min() < 1 or hit.min() < 1:
        raise AssertionError("incomplete prefix test")
    ambiguous = np.count_nonzero(times[::2] != times[1::2])
    if ambiguous:
        raise AssertionError(f"undecided first-passage times: {ambiguous}")
    data = np.vstack((times[::2], hit)) / level**2
    print(f"L={level}, final horizon {end}, unresolved {ambiguous}")
    print("  mean depth (50%, 90%, certificate)", data.mean(axis=1))
    print("  Monte Carlo SE", data.std(axis=1, ddof=1)/np.sqrt(COUNT))
    print("  ratio of sample means", data[2].mean()/data[1].mean())
    return data


def response(clock, levels, xi, eta):
    """Return precision, marginal response and standardized GLS error."""
    e = np.exp(-2*levels)
    value = slope = score = 0.
    for z, f, g in zip(clock[::-1], xi[::-1], eta[::-1], strict=True):
        den = 1 + e + e*value
        beta = (e*ALPHA-z)/den
        move = np.sqrt(e)*(ALPHA+z+z*value)/den
        score = (ALPHA-beta)*f + move*g + beta*score
        partial = move*move + (beta*beta)*value*slope
        value = ((z+ALPHA)**2 + (z*z+e*ALPHA**2)*value)/den
        slope = partial/value
    return value, slope, score/np.sqrt(value)


def test_score():
    rng = np.random.default_rng(SEED+2)
    errors = []
    for n in [1, 2, 5, 10, 20]:
        clock = np.exp(rng.uniform(-.6, .6, n))
        xi, eta = rng.normal(size=(2, n))
        velocity = np.zeros(n+1)
        velocity[0] = 1
        rows = []
        for i, r in enumerate(clock):
            new = ALPHA*velocity
            new[i+1] += 1
            rows.append(r*velocity+new)
            velocity = new
        m, b = np.array(rows)[:, 0], np.array(rows)[:, 1:]
        for s in (-1., 0., 1., 3., 6.):
            u = np.exp(-s)
            h = np.linalg.solve(b@b.T + u*u*np.eye(n), m)
            info = m@h
            expected = np.array([info, u*u*(h@h)/info, h@(b@xi+u*eta)/np.sqrt(info)])
            actual = response(clock, s, xi, eta)
            errors.append(np.max(np.abs(actual-expected)/(1+np.abs(expected))))
    np.testing.assert_array_less(errors, 1.e-9)
    print(f"Direct score and derivative tests {len(errors)}, max scaled discrepancy {max(errors):.3g}")


def sample_path(seed):
    rng = np.random.default_rng(seed)
    n = 24576
    levels = np.arange(8., 96.001, .125)
    clock = np.exp(2*rng.integers(0, 2, size=n)-1.)
    xi, eta = rng.normal(size=(2, n))
    _, slopes, scores = response(clock, levels, xi, eta)
    return levels, slopes, scores


def save(fig, name):
    fig.savefig(HERE/name, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def figures():
    plt.rcParams.update({
        "font.size": 9, "text.color": INK, "axes.labelcolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.spines.top": False,
        "axes.spines.right": False, "pdf.fonttype": 42,
    })
    fig, axes = plt.subplots(2, 2, figsize=(7.05, 3.75), sharex=True, layout="constrained")
    for j, seed in enumerate((SEED, SEED+5)):
        t, d, z = sample_path(seed)
        roots, zeros = t[:-1][np.diff(d > .5)], t[:-1][np.diff(z > 0)]
        print(f"Seed {seed}, left ends of root and zero brackets", roots, zeros)
        upper, lower = axes[:, j]
        upper.set_title(["A   An extra crossing", "B   Two turns, one crossing"][j],
                        loc="left", fontweight="bold", fontsize=10)
        upper.plot(t, d, color=TEAL, lw=1.7)
        lower.plot(t, z, color=RUST, lw=1.7)
        lower.axhline(0, color=INK, lw=.6, zorder=-1)
        for ax in (upper, lower):
            for x in roots:
                ax.axvline(x+.0625, color="#87989D", lw=.8, linestyle="--", zorder=-1)
            ax.set(xticks=np.arange(16, 97, 16), xlim=(8, 96))
        lower.set_xlabel(r"$s=\log(1/\epsilon)$")
    axes[0, 0].set_ylabel("response $D$")
    axes[1, 0].set_ylabel("velocity error $Z$")
    save(fig, "crossings.pdf")

    levels = [16, 32, 64]
    depths = [depth(level) for level in levels]
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.05, 2.85), layout="constrained")
    left.set_title("A   Frames needed", loc="left", fontweight="bold", fontsize=10)
    right.set_title("B   Laplace transforms at L = 64", loc="left", fontweight="bold", fontsize=10)
    x = np.linspace(.01, 8, 200)
    y = np.sqrt(x/2)
    f = 1/np.cosh(y)**2
    g = .5*(f+np.tanh(y)/y)
    for i, (label, color, theory) in enumerate(zip(
            ["50% in hindsight", "90% in hindsight", "90% certificate"],
            [INK, RUST, TEAL], [1/3, 1/3, .5], strict=True)):
        left.plot(levels, [d[i].mean() for d in depths], "o-", lw=1.3, ms=4,
                  label=label, color=color)
        if i:
            left.axhline(theory, color=color, linestyle=":", lw=.9)
            right.plot(x, [g, f][i-1], color=color, label=label, lw=1.3)
            probes = np.arange(1., 9.)
            transforms = np.exp(-probes[:, None]*depths[-1][i]).mean(axis=1)
            right.plot(probes, transforms, "o", color=color, ms=3)
    left.set(xticks=levels, ylim=(.26, .56), xlabel=r"$L=\log(1/\epsilon)$",
             ylabel=r"mean length divided by $L^2$")
    right.set(xlabel=r"Laplace parameter $\lambda$", ylabel=r"mean of $\exp(-\lambda T)$")
    left.legend(loc="center right", frameon=False, fontsize=8)
    right.legend(loc="upper right", frameon=False, fontsize=8)
    save(fig, "length.pdf")


if __name__ == "__main__":
    print("NumPy", np.__version__, "Matplotlib", matplotlib.__version__)
    print("Schedules", COUNT, "Seed", SEED, "Damping", ALPHA)
    test_products()
    test_score()
    figures()

