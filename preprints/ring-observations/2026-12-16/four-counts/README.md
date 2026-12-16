# When the entire history misses a ring’s period

[All studies](../) · [Lean entry point](../lean/TetraStereo/Combinatorics/UniversalRouteResults.lean) · [Reproduction package](reproduction.zip) · [Checksums](../../../../verification/records/ring-observations.sha256)

On 1,470 sites the specified four counts and even the full time record both recover the original prime period through 203 flips. At 204, two damaged patterns with different source periods agree at every tick. Every pooled affine three-site score invariant under a global color swap agrees on this pair. A four-site count gives 4,518 versus 4,590. The complete labelled word permits recovery through 209 flips.

[Paper (PDF)](four-counts.pdf) · [Three counts on 210 sites](../../../ring-witnesses/2026-12-16/) · [Independent calculation](replay.txt)

## How the size of the ring matters

The original pattern is nonconstant with prime period 2, 3, 5 or 7. Change the signs once. Launch a probe from each site toward every site of opposite sign. Each probe repeats that displacement. At tick *t*, record how many probes see a different sign from the one at their starting site.

| Sites | Four scheduled totals | Every tick | All labelled sites |
|---:|---:|---:|---:|
| 210 | 29 | 29 | 29 |
| 1,470 | 203 | 203 | 209 |

Each number is the greatest guaranteed number of correctable sign changes. Three fixed ticks already attain 29 on the smaller ring. The four-site statistic on the larger ring separates the displayed pair. Its performance on all pairs remains open.

## What is proved

For *n* = 210*m* with positive integer *m*, the specified four counts suffice up to ⌊*n*(1 + 2√46)/105⌋ changes. The Lean proof of the matching upper bound for every multiplier assumes a stated three-square implication. The paper uses Gauss–Legendre for that step. The two finite rows above need no such assumption. The limit inferior for the complete time record has a written argument and a formal calculation of the moment cancellation. A full Lean proof of that limit is still open.

The archive includes the literature comparison, TeX sources and a Python verifier. In a fresh extraction run `python3 -B paper/verify_route.py` and compare its output with `paper/replay.txt`.

## Selected statements

Names are relative to `TetraStereo.Combinatorics.Universal`.

- [`Recover.Intrinsic.Scaled.full_1470`](../lean/TetraStereo/Combinatorics/UniversalRecoverScaled.lean#L72)
- [`Recover.Intrinsic.Scaled.four_1470`](../lean/TetraStereo/Combinatorics/UniversalRecoverScaled.lean#L84)
- [`Recover.Intrinsic.AffineTest.three_iff`](../lean/TetraStereo/Combinatorics/UniversalRecoverThree.lean#L53)
- [`Recover.Intrinsic.AffineTest.first_difference`](../lean/TetraStereo/Combinatorics/UniversalRecoverFourSites.lean#L29)
- [`Recover.Intrinsic.Scaled.lower`](../lean/TetraStereo/Combinatorics/UniversalRecoverScaled.lean#L22)
- [`Recover.Intrinsic.Scaled.exact_radius`](../lean/TetraStereo/Combinatorics/UniversalRecoverScaled.lean#L36) (requires `ThreeSquares`)

## Reproduction

Extract the ZIP in its own directory. Run `sha256sum --check --quiet SHA256SUMS` there. The enclosed README gives the study guide, dependencies and replay instructions. The successful bounded build is recorded in `proofs/reports/UniversalRouteResults.log`. The linked entry point contains 22 direct kernel-authority checks. The archive supplies its dependencies within the project. These checks can repeat and do not count distinct theorems.
