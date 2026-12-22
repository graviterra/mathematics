# Mechanical refocusing and the forces a ring can hide

Michael Reale, Ph.D. · Graviterra · 22 December 2026

[Hexagon 2612.06111v1](https://hexagonmath.org/2612.06111v1) · [Read the 89-page PDF](https://hexagonmath.org/pdf/2612.06111v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## What can a launch reveal?

Suppose we know which destinations a system can reach from each starting position within a given kinetic budget. We do not observe the launch velocities, the paths or the time of arrival. The paper asks how many derivatives of final position suffice to tell whether two systems give the same observations.

The sharp order is $4r+3$ for smoothed central springs with a symmetric linear background when the reference uses at most $r\ge 1$ active scales per pair. The rival can use any finite number. The paper gives the hypotheses on the common sampling schedule and constructs four-site rings that attain this bound.

## Downloads and proof guide

| Material | Contents |
| --- | --- |
| [Complete TeX source](refocusing-hexagon.zip) | The original upload with `main.tex`, all six vector figures and the bibliography. Extract the ZIP and run pdfLaTeX twice on `main.tex`. |
| [Full Lean study](refocusing-lean.zip) | 609 study modules, 82 local dependencies, pinned project files, build helpers and replay records for Lean 4.28.0. |
| [Browse the proofs](lean/) | [Verification instructions](lean/README.md#audit-the-extracted-bundle-without-compiling-lean) · [Source hashes](lean/verification/replay.sha256) · [Replay log](lean/verification/replay.log) |
| [Package checksums](../../../verification/records/mechanical-refocusing.sha256) | SHA-256 digests for both ZIP files, with paths relative to the repository root. |

For the published layout use the [Hexagon PDF](https://hexagonmath.org/pdf/2612.06111v1). For a local build use the complete TeX source above. The publisher’s [file inventory](https://hexagonmath.org/api/v1/works/2612.06111v1/source) lists the six figure PDFs separately from the TeX file.

### Where to find each proof

| Result | Lean source |
| --- | --- |
| Sharp upper bound and identification | [Multi.positions and Multi.identify](lean/TetraStereo/Engine/RingRotorRefMultiResult.lean#L109) |
| Four-site examples attaining the bound | [Sharp.sharpness](lean/TetraStereo/Engine/RingRotorRefSharpResult.lean#L73) |
| Higher-dimensional volume law | [Antipodal.volume_law](lean/TetraStereo/Engine/RingRotorRefVolumeLaw.lean#L24) |
| Universal graph witness and generic rank | [Witness construction](lean/TetraStereo/Engine/RingRotorRefWitnessResult.lean#L19) · [Generic rank](lean/TetraStereo/Engine/RingRotorRefWitnessDense.lean) |
| Mixed graph stability | [Graph estimates](lean/TetraStereo/Engine/RingRotorRefMixedRateGraph.lean#L30) · [Network estimates](lean/TetraStereo/Engine/RingRotorRefMixedRateNetwork.lean) |

The replay record combines 597 modules from the preceding revision with 94 later modules. All 691 sources match their recorded hashes. The [proof map in the article](https://hexagonmath.org/pdf/2612.06111v1#page=71) gives the correspondence between statements and Lean declarations.

## The graph theorem

A spring stretches by a signed amount in each normal mode. Squaring each extension gives a vector for each edge. Forming all pairwise products of that vector’s entries gives a symmetric matrix. Can these matrices distinguish every edge, even when the springs themselves determine the modes?

For any finite connected simple graph with fixed positive vertex masses, the matrices are linearly independent outside a proper algebraic set of stiffnesses. The same test works for every orthonormal basis of internal modes.

Palomar covers this generic rank assertion of [Theorem E5a, pp. 48–50](https://hexagonmath.org/pdf/2612.06111v1#page=48). The sharp derivative orders and stability estimates have separate proofs. The broader study above records those checks.

| Record | Link |
| --- | --- |
| Palomar registration | [PALOMAR-2026-12-22-000176 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000176&version=1) |
| Lean 4.37.1 proof | [`Graviterra.Refocusing.graph_power_rank`](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/TetraStereo/Rank.lean#L24) |
| Independent statement | [`Challenge.lean`](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/Challenge.lean#L25) |
| Verified project | [`6016201bbfcf3d09fe17473037be01ce8abfa77d`](https://github.com/graviterra/mathematics/tree/6016201bbfcf3d09fe17473037be01ce8abfa77d) |
| Preservation | [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-22-000176-v1%2F6016201bbfcf3d09fe17473037be01ce8abfa77d) |
| Verification | [Palomar run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51122275141) · [Local checks](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/verification/README.md) |

## Authorship and licensing

Michael Reale directed the work at Graviterra. ChatGPT Astra and collaborating AI agents developed arguments, wrote Lean proofs and drafted the paper. OpenAI Codex agents assisted with internal review and preparation. See [page 73](https://hexagonmath.org/pdf/2612.06111v1#page=73) for the disclosure. The paper and figures carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original proof software carries [Apache 2.0](lean/LICENSE).
