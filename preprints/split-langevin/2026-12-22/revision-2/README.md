# Split Langevin dynamics and Brownian switching · revision 2

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

Hexagon published version 2 of both papers on 23 December 2026. Each Palomar registration covers one Lean theorem.

| Manuscript | Hexagon | PDF and sources | Palomar registrations |
|---|---|---|---|
| A statistical phase transition in split Langevin molecular dynamics | [2612.06161v2](https://hexagonmath.org/2612.06161v2) | [45 pages](launch-transition.pdf) · [TeX](source/launch-transition/launch-transition.tex) · [ZIP](launch-transition.zip) | [Exact launch](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) · [Two noise scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) |
| Brownian switching in split Langevin dynamics | [2612.06164v2](https://hexagonmath.org/2612.06164v2) | [47 pages](brownian-switching.pdf) · [TeX](source/brownian-switching/brownian-switching.tex) · [ZIP](brownian-switching.zip) | [Switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) · [Prediction](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) · [Inverse readings](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000014&version=1) |

Use the ZIPs in this table to compile the papers locally. They include all the PDF figures. The [eight-page proof supplement](../switch-proofs.pdf) is unchanged. The [first edition](../#first-edition) preserves the original texts, numerical examples and reproduction files.

## What changed

**Launch information.** The joint precision and storage limit now follows from the bounded iid clock in Lean. Exchanging the two drift lengths gives a deterministic relation between storage and the boundary magnetization of the reciprocal schedule. Theorem 2.2 explains why a single saved position can be more informative than a full delayed trajectory when the starting position is known. When both launch coordinates are unknown, neither experiment can always simulate the other in the equal split. The revision gives the exact criterion for the numerical record to dominate the delayed path. The common-boost comparison now allows a nonzero total force when translation along the boost leaves the force unchanged. The appendices explain how erasures affect the law and how to recover every visible linear direction in the matrix model, even with singular drifts. The new rotation proof tracks the surviving direction across restarts. For two-sided power densities, a single estimate now covers every shift. Its lower bound follows by repeating observations. In one dimension the finite recording radius excludes its endpoints for distinct visible levels. For a known start we give the exact information lost on an infinite fixed grid compared with the complete delayed future. Exact positions accumulating at the delay recover the entire phase there. The new proofs also cover removal of coupled kicks, finite-sample risk bounds and the classification of reported laws for rotating drifts.

**Brownian switching.** The new discrete proof of Section 3 gives expected costs of 1/6, 1/3 and 1/2 for the earlier, specified and later retrospective records in the units of the paper. The online cost is 1/2. Section 4 bounds the mean-square error of the local rotation using two observed endpoints. It gives a finite bound on the probability that their signs miss a crossing. The proof derives strict inequalities at the Brownian extrema and transfers the ordered roots to the molecular observations. For finite and infinite records it gives the joint limit of the conditional expected number of velocity crossings. The new proof constructs Brownian motion, proves the functional limit for the timing walk and identifies the local fitted curves and displacements. A measurable check detects unlisted zeros with probability of failure tending to zero. The fitted infinite velocity curve is a measurable function of countably many observed records. A new bound controls the squared supremum of the rotation error. The prediction proof now includes signed drift and the discrete walk on a single stream. Section 6 explains how countably many likelihood comparisons recover the turns, then derives the conditional law of the first ultimate minimum time and the information carried by observing it with the curve. It identifies the Fisher information using the derivative of the square-root density for every positive reference drift. It computes the information lost on dropping the time and explains why finite noisy panels and a single exact real number have different limits. The proof now constructs the coupling with the binary molecular clock and establishes both directions of comparison at each resolution.

## What readers can check

- [Coverage of all 37 numbered results](claims.md) identifies the hypotheses and precise scope of the proofs. The [proof guide](observations.md) explains the arguments and how to replay the proofs.
- The [Lean 4.28.0 source archive](observation-lean.zip) includes 1,237 modules, a build plan, an audit of 9,168 theorem entries in 1,236 imports and a separate replay of all 1,237 modules. The [maintained source snapshot](https://github.com/graviterra/stereolib/blob/dab666ec95b00dbdd55bcba25b12d653c40e3d36/TetraStereo/Engine/RingRotorSplitJointVelocityAudit.lean) fixes the exact revision. The [preceding archive](joint-response-lean.zip) and its [guide](proofs.md) document the earlier 318-module stage.
- The [standalone Lean 4.37.1 proof table](../#standalone-lean-4371-proofs) links each registration to its declaration, source commit, comparison report and verification runs.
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
