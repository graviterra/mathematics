# Universal reconstruction of finite systems of reversible moves

**Michael Reale, Ph.D.** · [Graviterra](https://www.graviterra.org/) · Research preprint · Revised 18 December 2026

[Hexagon 2612.04501](https://hexagonmath.org/2612.04501) · Version 1 · 19 December 2026

[**Read the paper**](reversible-reconstruction.pdf) · [Theorem 1 in Lean](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/Solution.lean) · [Verification report](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/VERIFICATION.md) · [TeX source](source/main.tex)

Two systems can have the same return count for every individual walk. What changes if you count how many starting states work for **all** walks in a list?

For a system of $n$ states with $1\le n\le 8{,}597$, compare every list of up to five walks, each shorter than $2n^2$. Each walk must return to the same starting state, and a blocked step fails the walk. Equality of all these counts is equivalent to the existence of one common relabelling preserving the named moves. Five bounds the number of walks per test. The number of tests can still be large.

[Seven-state example](../2026-12-16/#8-when-a-single-walk-suffices-and-when-it-fails) · [Why the stronger bound holds](../2026-12-16/#53-a-group-constraint-beyond-the-polynomial-optimum) · [Ring constraints](../2026-12-16/#9-application-to-finite-ring-constraints)

## Formal verification

The [standalone Lean 4.37.1 project](https://github.com/graviterra/mathematics/tree/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e) covers the three alternatives of Theorem 1 and gives a separate declaration for the five-word case. Local Comparator checks passed for both declarations with Lean, NanoDa and con-ron. The [replay record](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/verification/comparator.json) records the kernel results. The [original proof archive](../2026-12-16/verification.md) also addresses other results, including the polynomial optimum, ring networks and computational costs.

Palomar registered two Lean declarations on 19 December 2026 under [PALOMAR-2026-12-19-000304 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000304&version=1) ([archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-19-000304-v1%2Ff506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e)). The [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50387955010) covers `Graviterra.Reversible.reconstruction` (Theorem 1) and `Graviterra.Reversible.five_bounded` (the five-word case through 8,597 states). The manuscript has not undergone independent peer review.

## Contributions and citation

Michael Reale, Ph.D., directed the research at Graviterra and maintains it. ChatGPT Astra performed the mathematical search and original Lean formalization. Codex prepared the pdfLaTeX edition, assisted with editing and ported the selected proof to the newer toolchain.

> Reale, Michael. *Universal reconstruction of finite systems of reversible moves*. Graviterra, 16 December 2026, revised 18 December 2026. Theorem 1.

See the [16 December edition](../2026-12-16/) for the original text and evidence. This revision updates the typesetting, wording, contributor information and verification links. The statements, mathematical expressions, tables and figures retain their original content. The [article and original figures](../../../CITATION.md#licenses-by-material) are available under CC BY 4.0. The [proof code](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/LICENSE) uses Apache 2.0.

<details>
<summary>Source package, metadata and reproduction</summary>

* [Hexagon source ZIP](reversible-reconstruction-hexagon.zip) · [Title](title.txt) · [Abstract](abstract.txt) · [SHA-256 checksums](SHA256SUMS)
* Primary subject `math.CO`, secondary subject `math.GR`. MSC 2020 codes `05C60`, `05E18`, `20B05`.
* The archive contains `main.tex`, `block.pdf` and `reciprocals.pdf`. Extract into an empty directory and run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex` twice. The tested build used pdfTeX 1.40.29 with TeX Live 2026.
* The proof project uses repository `graviterra/mathematics` at commit [`f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e`](https://github.com/graviterra/mathematics/tree/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e). Its project directory is the repository root. [Comparator configuration](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/comparator.json) and [formalization metadata](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/formalization.yaml) use the default paths.

</details>
