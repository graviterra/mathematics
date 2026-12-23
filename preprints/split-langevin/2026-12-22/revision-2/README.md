# Split Langevin dynamics and Brownian switching · revision 2

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

| Manuscript | Revised PDF | TeX and figures | Hexagon record |
|---|---|---|---|
| A statistical phase transition in split Langevin molecular dynamics | [44 pages](launch-transition.pdf) | [Source](source/launch-transition/launch-transition.tex) · [ZIP](launch-transition.zip) | [2612.06161](https://hexagonmath.org/2612.06161) |
| Brownian switching in split Langevin dynamics | [45 pages](brownian-switching.pdf) | [Source](source/brownian-switching/brownian-switching.tex) · [ZIP](brownian-switching.zip) | [2612.06164](https://hexagonmath.org/2612.06164) |

These are the authors’ second revisions on GitHub. Both Hexagon records showed version 1 when this edition was prepared. The [eight-page proof supplement](../switch-proofs.pdf) is unchanged. The [first edition](../) preserves the original texts, numerical examples and reproduction files.

## What changed

**Launch information.** Theorem 2.2 explains why a single saved position can be more informative than a full delayed trajectory when the starting position is known. When both launch coordinates are unknown, neither experiment can always simulate the other in the equal split. The revision gives the exact criterion for the numerical record to dominate the delayed path. The common-boost comparison now allows a nonzero total force when translation along the boost leaves the force unchanged. The appendices explain how erasures affect the law and how to recover every visible linear direction in the matrix model, even with singular drifts. The new rotation proof tracks the surviving direction across restarts. For two-sided power densities, a single estimate now covers every shift. Its lower bound follows by repeating observations. In one dimension the finite recording radius excludes its endpoints for distinct visible levels. For a known start we give the exact information lost on an infinite fixed grid compared with the complete delayed future. Exact positions accumulating at the delay recover the entire phase there. The new proofs also cover removal of coupled kicks, finite-sample risk bounds and the classification of reported laws for rotating drifts.

**Brownian switching.** The new discrete proof of Section 3 gives expected costs of 1/6, 1/3 and 1/2 for the earlier, specified and later retrospective records in the units of the paper. The online cost is 1/2. Section 4 bounds the mean-square error of the local rotation using two observed endpoints. It gives a finite bound on the probability that their signs miss a crossing. The proof derives strict inequalities at the Brownian extrema and transfers the ordered roots to the molecular observations. For finite and infinite records it gives the joint limit of the conditional expected number of velocity crossings. The fitted infinite velocity curve is a measurable function of countably many observed records. A new bound controls the squared supremum of the rotation error. The prediction proof now includes signed drift and the discrete walk on a single stream. Section 6 explains how countably many likelihood comparisons recover the turns, then derives the conditional law of the first ultimate minimum time and the information carried by observing it with the curve. It identifies the Fisher information using the derivative of the square-root density for every positive reference drift. It computes the information lost on dropping the time and explains why finite noisy panels and a single exact real number have different limits. The proof now constructs the coupling with the binary molecular clock and establishes both directions of comparison at each resolution.

## What readers can check

- [Coverage of all 37 numbered results](claims.md) identifies the hypotheses and the remaining written steps. The [proof guide](observations.md) explains the arguments and how to replay the proofs.
- The [Lean 4.28.0 source archive](observation-lean.zip) includes 1,042 modules, a build plan, an audit of 8,306 theorem entries in 1,041 imports and a separate replay of all 1,042 modules. The [maintained source snapshot](https://github.com/graviterra/stereolib/blob/6ae0d4878a77296a8ce38b2d3bdd2b5b804403c4/TetraStereo/Engine/RingRotorSplitJointScoreAudit.lean) fixes the exact revision. The [preceding archive](joint-response-lean.zip) and its [guide](proofs.md) document the earlier 318-module stage.
- The [standalone Lean 4.37.1 comparisons](../#standalone-lean-4371-proofs) cover five statements. Each has a separate permanent record. [Palomar · switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) · [Palomar · prediction](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) · [Palomar · exact launch](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) · [Palomar · two scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) · [Palomar · inverse readings](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000014&version=1)
- For the original synthetic examples and figure calculations, use the [numerical files](../numerics/) and [reproduction archive](../reproduction.zip). The figures in these two source ZIPs are unchanged.

Verify the [checksums](SHA256SUMS) from this directory before generating new files. Each manuscript archive has its main TeX file at the root. Run the following in a fresh copy with Tectonic available.

~~~sh
sha256sum -c SHA256SUMS
unzip -q launch-transition.zip -d launch
unzip -q brownian-switching.zip -d brownian
(cd launch && tectonic launch-transition.tex)
(cd brownian && tectonic brownian-switching.tex)
~~~

PDF metadata can vary across builds. The page counts and extracted text of the clean builds matched the reviewed copies. For attribution, include the manuscript title, byline, revision number and Git commit. Original writing and figures are distributed under CC BY 4.0. See the [licensing guide](../../../../CITATION.md#licenses-by-material) for software and third-party material.
