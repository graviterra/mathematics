# An exponential separation between two and three rounds of single-qubit measurements

**Michael Reale, Ph.D. · Graviterra · 19 December 2026**

[**Read the paper**](quantum-rounds.pdf) · [Hexagon 2612.04507](https://hexagonmath.org/2612.04507) · [Lean theorem](QuantumRoundSeparation.lean) · [Verification guide](VERIFICATION.md) · [Lean replay archive](lean-replay.zip) · [TeX source](quantum-rounds-hexagon.zip)

[PALOMAR-2026-12-21-000096 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000096&version=1) · [Lean 4.37.1 project](https://github.com/graviterra/mathematics/tree/0a58a8fe4c5b323e89e8b58174f6295062b5ec58) · [Independent statement](https://github.com/graviterra/mathematics/blob/0a58a8fe4c5b323e89e8b58174f6295062b5ec58/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/0a58a8fe4c5b323e89e8b58174f6295062b5ec58/Solution.lean#L55) · [Local Comparator report](https://github.com/graviterra/mathematics/blob/0a58a8fe4c5b323e89e8b58174f6295062b5ec58/verification/comparator.json) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-21-000096-v1%2F0a58a8fe4c5b323e89e8b58174f6295062b5ec58)

On the same pair of orthogonal pure states, two rounds of separate single-qubit measurements require exponentially many fresh copies to reach two-thirds success. With a third round, projective measurements on **one copy** beat three-quarters success.

The states hide a sign in the interference between two branches. A two-round measurement with fully refined outcomes necessarily reveals some information about which branch was present. This limits the remaining signal about the sign. Three rounds allow a choice of bases that equalizes the branch probabilities while keeping enough of the phase to make a decision.

## Exactly what changes

A round measures previously unused sites in parallel. The next basis choices may depend on every earlier report. Each site is used at most once. Earlier copies can guide later trials. The test uses finite decision trees, equal priors and no interleaving of copies.

| Allowed measurements | Guarantee on the same pair |
| --- | --- |
| Two rounds per copy, arbitrary finite one-qubit POVMs | Success at least 2/3 requires at least η⁻ⁿ/3 copies in expectation under either hypothesis, for an absolute 0 < η < 1 |
| Three rounds, one-qubit projective measurements | Success at least (3 + (3/5)ⁿ)/4 on one copy |

Here n counts disjoint six-cycles alternating in the same perfect matching. On a connected family of 50h-spin honeycomb patches one can take n = 7h. The proof gives no practical numerical estimate of the exponential rate. The upper bound distinguishes two known hypotheses. The lower bound also constrains certifiers required to reject the orthogonal rival.

## Where the result stands

This is a focused account of Section 11 of [*How many phases can a benzenoid hide?*](../../clar-readout/2026-12-18/manuscript.pdf). It includes the four explicit polynomial certificates, a certification corollary and a common Lean statement for both bounds. Section 3 compares earlier results on communication rounds, restricted alphabets, and adaptation between copies. No claim of historical priority or experimental implementation is made.

Hexagon published the [preprint](https://hexagonmath.org/2612.04507v1) on 19 December 2026. The [pinned proof guide](https://github.com/graviterra/mathematics/blob/3b516fcf89dd4256cd18ffbfb098e1f178f4e456/preprints/quantum-rounds/2026-12-19/VERIFICATION.md) covers a separate kernel replay of 451 project modules after a bounded, cache-assisted build. The [Palomar verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50741213814) covers Theorem 1 and Corollaries 2 and 3 in a single statement.

Michael Reale directed and maintains the research and reviewed the main ideas, relevant literature and community interest. ChatGPT Astra carried out the original search and Lean formalization. Codex drafted this article, combined the formal results and checked the certificates. The [manuscript and figure](main.tex) are CC BY 4.0. Lean sources are Apache 2.0.
