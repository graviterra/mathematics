# How many phases can a benzenoid hide?

**Graviterra · Expanded preprint · 18 December 2026**

[Read the paper](manuscript.pdf) · [Run the interactive experiments](https://www.graviterra.org/clar-number) · [Proof map and reproduction](verification.md) · [What is already known?](novelty-audit.md) · [Download the source package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/clar-readout/2026-12-18/reproduction.zip)

Seven disjoint alternating rings can hide seven independent choices. On the 50-site example, **128 mutually orthogonal states** give exactly the same joint outcome probabilities under every sitewise choice of X or Z. Yet one carefully arranged measurement using X, Y and Z determines every state in the span of the matching singlets, even a mixture. One measurement setting means one choice of axes for all runs. A single copy supplies just one outcome.

| Solid patch | Drawings | Clar number | Largest pure X/Z fiber | Largest pure common-axis fiber |
|---|---:|---:|---:|---:|
| 28 sites | 34 | 4 | 16 | 16 |
| 38 sites | 136 | 5 | 32 | 32 |
| 50 sites | 680 | 7 | 128 | Continuum |

The 38-site result illustrates why the maximum alone can mislead. One common-axis table has four isolated solutions that split into two distinguishable conjugate pairs when X/Z data become available. On a connected chain of 50-site patches, a common-axis table can hide a torus with 2ʰ − 1 free phases on 50h sites.

## Where to look

- Sections 1–4 derive the sharp Clar result, its failure on a ten-cycle and the support test.
- Sections 5–7 distinguish a finite ambiguity, a circle and a family of tori.
- Sections 8–11 give the fixed Pauli pattern, optimal numbers of settings under different promises and finite-copy bounds. Theorem 20 is the one-setting theorem.
- Sections 12–17 study the number of sites, the rank of competing mixtures and the choice of extra measurements. The exact minimum for one fixed supplementary list is still open.

The file [manuscript.tex](manuscript.tex) is self-contained. The [Lean plan](lean/plan.txt) includes all 1,421 local modules of the selected targets. The [guide](verification.md) explains the incremental checks, formal hypotheses and limitations. The three Python programs run without external packages. [SHA256SUMS](SHA256SUMS) covers the package contents. The ZIP itself is covered by the repository verification manifest.

This AI-assisted mathematical preprint concerns a specified spin model. Historical priority, independent peer review and experimental validation are separate questions. The [17 December edition](https://github.com/graviterra/mathematics/tree/main/preprints/clar-readout/2026-12-17) remains available. See the [Stereolib proof guide](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/clar-readout.md) for the library edition.
