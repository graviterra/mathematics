# A point that passes the cubic tests needs five labels

**Under the two cubic hypotheses below, a new point cannot lie on the line through any two labels.** In fact every set of labels spanning the point must span the whole four-dimensional space.

[Five-label theorem](lean/TetraStereo/Combinatorics/RatioFive.lean#L13) · [Line exclusion](lean/TetraStereo/Combinatorics/RatioFive.lean#L35) · [Distinct ratios](lean/TetraStereo/Combinatorics/RatioFive.lean#L51) · [Kernel log](evidence/kernel.log) · [Source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/ratio-2026-12-16/reproduction.zip)

## Hypotheses and conclusion

Work over the field with *p* elements, for any prime *p*. Take a finite labelled family of four-coordinate vectors in which no mixed list of length *p* sums to zero. Repetitions are allowed. Let *q* be different from every label. Assume two identities hold for every polynomial *f* of total degree at most three, including constants.

- Weights *w* reproduce the value at *q*, so the sum of *wᵢ f(vᵢ)* equals *f(q)*.
- A nonzero vector of weights *h* gives a relation, so the sum of *hᵢ f(vᵢ)* is zero.

Every *hᵢ* is nonzero. The values *wᵢ / hᵢ* are pairwise distinct. Every subset whose affine span contains *q* has at least five labels. The hypotheses concern all labels. The conclusion applies to every subset, even one unrelated to the chosen weights.

## How the proof works

1. [Every representation has full affine span](lean/TetraStereo/Combinatorics/RatioSupport.lean#L12). If its support lay in a hyperplane, deleting one coordinate would preserve the zero-sum test. In three coordinates the resulting quadratic relations force the support onto a line. A last linear test contradicts the total weight of one.
2. [Two free arguments in the zero-sum indicator](lean/TetraStereo/Combinatorics/RatioAction.lean#L29) show that dividing a quadratic relation termwise by *h* gives an affine reading on the labels. This uses the contraction method of [Wu and Peng](https://doi.org/10.5281/zenodo.25068162). Thus multiplying any affine reading vanishing at *q* by the ratios gives another affine reading on the labels.
3. Subtracting a scalar multiple of *h* from *w* preserves the first identity. By step 1, multiplying by the shifted ratios is injective on affine readings vanishing at *q*. Two equal ratios would make every output of one such map vanish at two different labels, leaving too few independent readings.
4. Suppose a proper affine span of labels contained *q*. Choose a nonzero affine reading vanishing on that span with [as few nonzero entries as possible](lean/TetraStereo/Combinatorics/RatioInvariant.lean#L46). Subtract the ratio at one of those entries from every ratio, then multiply. The result is still affine and vanishes on the given labels, hence also at *q*. It loses an entry and remains nonzero, a contradiction.

## Scope

The motivation is to exclude a midpoint as an additional lattice point on a four-dimensional face in the five-dimensional problem. Applying this theorem requires constructing the two cubic identities on that face. This package does not supply that geometric reduction or a numerical upper bound of 124. The [checked numerical result](https://github.com/graviterra/mathematics/tree/bfbca8d8c51653da848a94df146d615f510a6778/preprints/zakharov/lattice-2026-12-16) remains 42 ≤ L(5) ≤ 125.

## Verification

The [plan](lean/plan.log) covers 19 local modules, including five additions. Focused builds used cached dependencies, a 4 GiB aggregate limit and zero swap. The isolated checker compared the source and build fingerprints before replaying all 19 modules under a 5 GiB limit with zero swap. The endpoints allow only Lean’s standard logical principles. Independent mathematical review is pending.

Download and extract the source archive. It includes the 19 sources, build records, dependency pins, licences and tools. Use Linux with Bash, Git, Python 3.11 or newer, user systemd and cgroup memory controls. Set `CACHE_ROOT` to a project with matching Lake files, Lean toolchain and compiled Mathlib package cache. Check the archive and inspect the single-target plan first.

```bash
sha256sum -c SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

To build that target and replay it in an isolated directory, run the following from the same extracted directory.

```bash
set -euo pipefail
log=$(mktemp)
bash lean/replay.sh "$CACHE_ROOT" --run | tee "$log"
project=$(sed -n '1s/^Isolated directory //p' "$log")
bash lean/recheck.sh "$project"
```

Graviterra · Research with ChatGPT Astra · 16 December 2026
