# When does one observation determine every future experiment?

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Read the 13-page paper](article.pdf) · [LaTeX source](source/article.tex) · [Prior work](PRIORITY.md) · [Lean project](https://github.com/graviterra/reconstruction-proofs/tree/541e1c7eca979b990518a84dc590edb0098a7cb5/closure-rigidity) · [93 checked statements](https://github.com/graviterra/reconstruction-proofs/blob/541e1c7eca979b990518a84dc590edb0098a7cb5/closure-rigidity/THEOREMS.md) · [Hashes](SHA256SUMS)

Suppose we know exactly when adding one more label leaves every one-probe maximum unchanged. We have lost the scores. Can we still tell what will happen when probes are repeated and their scores added?

**Theorem 1 gives a two-copy test.** Compare all real additive realizations of the one-probe closure. If they agree on what can be detected through two probes, then at every finite budget the result is determined, even for word rankings that need only respect unanimous comparisons. A single experiment that happens to look stable at budget two does not establish this hypothesis.

**Theorem 7 explains how much can vary even with the original rankings fixed.** Choose a hidden target, a set of rivals and an irredundant set of probes whose individual wins together cover the rivals. Prescribe positive counts on that support, with gcd one. Through any chosen budget including those counts, we can make their multiples the only winning count vectors. Theorem 8 shows why the horizon matters.

| Question | Pages |
|---|---|
| Which one-probe closures determine all later budgets? | 2–5 |
| Can release be inevitable with no common deadline? | 1 and 6 |
| What first times and winning proportions can fixed rankings support? | 7–9 |
| How many strict refinements recover a tied history? | 10–11 |
| What was already known, and what was mechanically checked? | 12–13 |

## Evidence and scope

The [proof guide](https://github.com/graviterra/reconstruction-proofs/blob/541e1c7eca979b990518a84dc590edb0098a7cb5/closure-rigidity/README.md) maps all ten numbered results to Lean. The [evidence](https://github.com/graviterra/reconstruction-proofs/tree/541e1c7eca979b990518a84dc590edb0098a7cb5/closure-rigidity/verification) records a local sandboxed Comparator run with Lean, Nanoda and Con-Ron and a separate Lean checker replay of 29 local modules and Solution. The local modules were rebuilt from source with cached dependencies. The count includes supporting declarations. The scope of the formalization is the mathematics of this paper. Historical priority is a separate research judgment.

This is a standalone follow-up to [One more copy](https://hexagonmath.org/pdf/2612.06669v1). Its 93 statements have their own index and are outside the [original six-paper inventory](../../reconstruction/2026-12-22/). The GitHub release is a preprint. It does not carry a new Hexagon publication or Palomar registration.

The PDF was typeset with Tectonic 0.17.0. From this directory run `tectonic --outdir . source/article.tex` to produce a fresh copy. The [repository license](../../../LICENSE) covers the paper. The Lean project has its own license.
