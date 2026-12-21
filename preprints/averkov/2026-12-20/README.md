# The maximum volume of maximal hollow lattice polytopes

**Michael Reale, Ph.D. · [Graviterra](https://www.graviterra.org/) · 20 December 2026**

[**Read the paper**](Averkov.pdf) · [Hexagon 2612.05094](https://hexagonmath.org/2612.05094) · [TeX source](main.tex) · [Lean theorem](lean/TetraStereo/HollowLiteral.lean#L99) · [Proof map](lean/) · [Verification report](lean/verification/) · [Lean replay archive](lean-replay.zip)

[PALOMAR-2026-12-21-000095 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000095&version=1) · [Lean 4.37.1 project](https://github.com/graviterra/mathematics/tree/1e3d5de91f8c9ad3b7393b23494b5417d36efd74) · [Independent statement](https://github.com/graviterra/mathematics/blob/1e3d5de91f8c9ad3b7393b23494b5417d36efd74/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/1e3d5de91f8c9ad3b7393b23494b5417d36efd74/TetraStereo/HollowLiteral.lean#L103) · [Local Comparator report](https://github.com/graviterra/mathematics/blob/1e3d5de91f8c9ad3b7393b23494b5417d36efd74/verification/comparator.json) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-21-000095-v1%2F1e3d5de91f8c9ad3b7393b23494b5417d36efd74)

The [Palomar verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50740160904) checks Theorem 1, including attainment and the equality classification. The Lean 4.37.1 proof uses 114 supporting modules. The original Lean 4.28.0 release also proves the sharp projection corollary.

The box $[0,N]^{d-1}\times[0,1]$ contains no lattice point in its interior. In dimension at least two, increasing the positive integer $N$ gives hollow lattice polytopes of arbitrarily large volume. Each box can still be enlarged. What happens when **no larger hollow lattice polytope contains the original one**?

## The sharp bound

In [Conjecture 8](https://arxiv.org/pdf/1803.04852#page=10), Averkov proposes a specific simplex. Theorem 1 proves the bound and the equality case. For every full-dimensional hollow lattice polytope $P$ maximal under inclusion in dimension $d\ge 1$,

$$
d!\,\operatorname{vol}(P)\le (s_d-1)^2,
\qquad s_1=2,\quad s_{i+1}=1+\prod_{j=1}^{i}s_j.
$$

Equality holds precisely for affine lattice images of the simplex with vertices at the origin and the axis intercepts $s_1,\ldots,s_{d-1},s_d-1$. An affine lattice equivalence carries the entire integer lattice onto itself.

| Dimension | Axis intercepts | Maximum normalized volume | Ordinary volume |
| --- | --- | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 2, 2 | 4 | 2 |
| 3 | 2, 3, 6 | 36 | 6 |
| 4 | 2, 3, 7, 42 | 1,764 | 73.5 |

## Why the hollow case needs a new argument

The projection argument of [Liu, Tang, Tao and Zhang](https://tygerliu.github.io/pub/ZPW-Volume-Conjecture.pdf) uses a fibre containing an interior lattice point. For a hollow polytope, the fibre over an interior lattice point of a projected image is itself hollow. Section 7 shows how to increase the projection rank while controlling affine first moments. Section 8 derives the shape of the simplex from equality in the last one-dimensional fibre.

Section 9 gives a second sharp result in dimension at least two. At or above the volume threshold, a full-dimensional hollow lattice polytope either has a hollow lattice projection of codimension one or is equivalent to the maximizing simplex. The [Lean proof](lean/TetraStereo/HollowSharpProjection.lean#L124) covers this alternative directly. The application to reverse Chvátal–Gomory rank in the paper also uses an [external characterization](https://arxiv.org/pdf/1211.0388#page=2) outside the formalization.

## Checking the result

The [readable statement](lean/TetraStereo/HollowLiteral.lean) uses ordinary volume. The [underlying theorem](lean/TetraStereo/HollowAverkov.lean#L16) multiplies by $d!$. Both use dimension $k+1$ and put the last intercept first. The [printed declarations](lean/verification/theorem.txt) include the allowed axioms.

The original verification used Lean 4.28.0. It rebuilt 137 project modules and their required package dependencies from source, then added three modules on that foundation. The [combined replay](lean/verification/combined.log) checked the environment of all 140 local modules. The [replay instructions](lean/REPLAY.md) explain the process and its assumptions. The checks apply to these sources and formal statements. Historical priority, mathematical interpretation and external peer review are separate questions.

Michael Reale directed the research and maintains the formalization at Graviterra. ChatGPT Astra conducted the mathematical search, developed the Lean proofs and drafted the manuscript. Codex agents checked arguments and references, edited the manuscript and prepared verification materials. See the [source archive](averkov-hexagon.zip) and [licensing terms](../../../CITATION.md#licenses-by-material).
