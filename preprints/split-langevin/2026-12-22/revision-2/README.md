# Split Langevin dynamics and Brownian switching · revision 2

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

| Manuscript | Revised PDF | TeX and figures | Hexagon record |
|---|---|---|---|
| A statistical phase transition in split Langevin molecular dynamics | [42 pages](launch-transition.pdf) | [Source](source/launch-transition/launch-transition.tex) · [ZIP](launch-transition.zip) | [2612.06161](https://hexagonmath.org/2612.06161) |
| Brownian switching in split Langevin dynamics | [36 pages](brownian-switching.pdf) | [Source](source/brownian-switching/brownian-switching.tex) · [ZIP](brownian-switching.zip) | [2612.06164](https://hexagonmath.org/2612.06164) |

These are the authors’ second revisions on GitHub. Both Hexagon records showed version 1 when this edition was prepared. The [eight-page proof supplement](../switch-proofs.pdf) is unchanged. The [first edition](../) preserves the original texts, numerical examples and reproduction files.

## What changed

**Launch information, pp. 3, 12–15 and 21–22.** Theorem 3.4 now treats the whole response curve together with any countable list of prescribed positive scales and noise divisors. On each interval where the limiting slope is zero or one, the derivative error has a fixed sign. This turns a bound on the height error into an integral bound on the slope error. The revised proof guide gives a direct convergence-in-law argument and covers the two-launch minimax test for a full record.

**Brownian switching, pp. 9, 11 and 36.** Section 3.3 proves directly on the walk that requiring the two opposite certificates costs the same to leading order as requiring one. Lemma 4.1 now isolates the exceptional infinite schedule with marginal response identically one half. The final section separates the online cost proof from the remaining weak limits for retrospective stopping.

## What readers can check

- The [table of all 37 numbered results](claims.md) records the hypotheses and the remaining written steps. The [proof guide](proofs.md) explains the new arguments and the verification procedure.
- The [Lean 4.28.0 source archive](joint-response-lean.zip) includes 318 modules, the build plan and replay records. The [maintained source snapshot](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitExtensionAudit.lean) fixes the exact proof revision. The standalone Lean 4.37.1 comparisons linked in the [first edition](../#standalone-lean-4371-proofs) apply to five specific statements.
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
