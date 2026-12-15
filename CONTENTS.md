# Eleven questions from the geometry of rings

[Illustrated overview](OVERVIEW.pdf) · [Papers and data](preprints/) · [Index by subject](catalogue/) · [Proof register](formalizations/)

A family brings together arguments, examples and checks that address the same question. The numbering stays fixed across editions. The evidence in the last column applies only to the result named there.

## Which arrangements can exist?

| Family | Central question | Evidence |
|---|---|---|
| [002 · Simultaneous closure](families/002/) | When do separate cycle tests imply a single set of heights? | [Written graph classification](preprints/overlap/). A separate [Lean proof](formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) checks all eight-site words in a fixed projection model. |
| [009 · Fixed-length polygons](families/009/) | Which strings of positive, negative and flat bends can occur close to a convex planar ring? | [Written converse with prescribed zeros](preprints/puckering/), exact examples and a separate mirror theorem. |
| [010 · Local tests](families/010/) | How many turns must be checked together to detect a collision? | [Lean statements](formalizations/lean/TetraStereo/Combinatorics/HexagonCageResults.lean) and [finite replays](verification/). |
| [011 · Common realization](families/011/) | Can one placement satisfy every supplied geometric constraint? | [Lean decision theorem](formalizations/lean/TetraStereo/Combinatorics/UniversalResults.lean) and [exact coordinate example](verification/data/cyclotetradecane.json). |

## What counts as a different configuration?

| Family | Central question | Evidence |
|---|---|---|
| [003 · Straight-edge motion](families/003/) | Can an unknotted cage differ from its mirror? | Written classification and exact enumeration of 486,720 graph and point-order combinations. |
| [006 · Configuration spaces](families/006/) | When do motion and a single atom correspondence identify two structures? | Lean lemmas on connected cells and relabeling. The general semialgebraic decision argument is written. |
| [007 · Structure exchange](families/007/) | Can a conversion silently double the number of possible answers? | Lean completion counts and version-specific tests of 621 partial and complete observations. |
| [008 · Chords and shapes](families/008/) | How can a musical ambiguity become a tool for measuring molecular shape? | [Recorded examples](experiments/), exact finite counts and a [molecular construction](preprints/fiber/). |

## What does arithmetic reveal?

| Family | Central question | Evidence |
|---|---|---|
| [001 · Empty simplices](families/001/) | How many independent generators can a lattice quotient require? | [Written argument](preprints/reslift/) for the logarithmic deficit, with earlier zero-sum estimates. |
| [004 · Binary coverage](families/004/) | Can the same decoder coexist with a different number of missing lattice classes? | [Written sharp bound](preprints/seam/), supporting Lean lemmas and [explicit examples](preprints/one-decoder/). |
| [005 · Parity under joining](families/005/) | Can every proper connected part pass a test while the whole tree fails? | [Written tree construction](preprints/join/) with hidden coordinates and finite checks. |

[How to interpret evidence](METHODOLOGY.md) · [Latest changes](HISTORY.md) · [Home](README.md)
