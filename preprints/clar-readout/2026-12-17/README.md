# How many phases can a benzenoid hide?

**Graviterra · Research preprint · 17 December 2026**

[**Read the paper · 17 pages**](manuscript.pdf) · [TeX and figures](manuscript.tex) · [Download reproduction ZIP](reproduction.zip) · [Literature and falsification audit](novelty-audit.md) · [What Lean proves](verification.md)

A spin measurement can lose seven bits of information on a graph of just 50 sites. There are **128 mutually orthogonal states** that give exactly the same joint probabilities when each site is measured independently along X or Z. No larger set of distinct pure rays gives the same data. On the very same graph, limiting every site to a common axis leaves an entire circle of states indistinguishable.

| Graph | Matchings | Clar number | Maximum with independent X/Z choices | One axis |
|---|---:|---:|---:|---|
| 28 sites, benzo[a]coronene skeleton | 34 | 4 | 16 | 16 under the verified finite incidence condition |
| 50 sites, 17 faces | 680 | 7 | 128 | A continuum already on three drawings |

The physical model assigns a singlet to each edge of a perfect matching and allows coherent superpositions. These results use exact labelled probabilities and make no claim about experimental preparation, molecular stability or historical priority.

## Why the two answers differ

An alternating hexagon has two local drawings. Taking the right complex superposition and its conjugate gives two orthogonal states that all real product probes confuse. Seven disjoint switches allow seven independent choices. The difficult direction is excluding extra states. Factoring the amplitude polynomial accounts for every pure competitor. Two isolating strings per bond force the factors to respect active bonds. Each genuinely complex factor therefore needs a separate alternating region.

For the one-axis counterexample, write the three drawings as P, Q and R. The two vectors P and Q − R have disjoint computational supports. Their relative phase can run around the unit circle without changing any one-axis probability. Measuring X on just two chosen sites exposes its cosine if all other outcomes are retained.

## What was checked

* [The main Lean endpoints](lean/TetraStereo/Combinatorics/UniversalMolClarLaw.lean) prove the graph packing law, both concrete maxima including orthogonal attainment, and the circle on the same adjacency table. The general solid-graph corollary uses the published graph theorem as an explicit input. Independent integer weight certificates remove that dependency on the two examples.
* [The weighted rank theorem](lean/TetraStereo/Combinatorics/UniversalMolClarThreshold.lean) gives both directions of the logical threshold under the specified Gram conditions. The reduction from actual physical marginals to this model, the real-target result and several additional arguments remain manuscript proofs. See the [proof map](verification.md).
* [The independent Python replay](check_clar_readout.py) computes the graph census, the 398 pivot columns, a six-spin kernel minor and 15 small rank witnesses. [Expected output](checks.txt) is provided. The replay does not read any private datasets.

## Reproduce the results

In this directory or the unpacked archive, run

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_clar_readout.py
tectonic manuscript.tex
~~~

The script uses Python 3.10 or later with assertions enabled. The figures are embedded in the TeX source. Tectonic 0.17.0 may fetch packages on first use. A rebuild can change PDF metadata.

For a kernel replay, start from the [matching Stereolib revision](https://github.com/graviterra/stereolib/tree/624c138b4d097f9b6a10afdffed681e61e18a1c8). The [bounded replay guide](verification.md#recheck-the-proofs) gives the exact target and resource constraints. Compare the [16 checked source hashes](lean/checked-targets.sha256) from the Stereolib root. The [plan](lean/plan.txt) selects the local dependency closure. The Lean directory is a source snapshot. External dependencies and the bounded build helper are supplied separately by the pinned project.

The package manifest covers the individual files. The enclosing repository manifest additionally pins the ZIP. The [collection license guide](https://github.com/graviterra/mathematics/blob/main/CITATION.md#licenses-by-material) applies. The software license is included in [lean/LICENSE](lean/LICENSE).
