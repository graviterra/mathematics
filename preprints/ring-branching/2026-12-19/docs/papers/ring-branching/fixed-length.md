# What fixed bond lengths reveal about ring symmetry

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

[Follow-up on arbitrary fused and bridged networks with all bond lengths fixed](network.md)

[Research note source](fixed-length.tex) · [Geometry and exact bound](../../../TetraStereo/Combinatorics/UniversalRingFlexSharp.lean) · [Four-site contrast](../../../TetraStereo/Combinatorics/UniversalRingFlexContrast.lean) · [Coset compatibility](../../../TetraStereo/Combinatorics/UniversalRingFlexLocal.lean)

## How to read the result

Take a known cycle of distinct points in three-dimensional space. A hidden colouring can distinguish vertices and directed edges. A measurement identifies exactly the complete squared-distance tables related by a colour-preserving relabelling. We use only whether readings coincide. A fixed sample consists of relabelled copies of one shape with trivial metric symmetry. Each address must preserve the original geometry and the cycle. All those copies must be accessible. The colours and their symmetry group are hidden from the decoder.

For every cycle of size at least five with a bend, a suitable shape exists in every open window around the centre with all edge lengths locked. The schedule and shape can be chosen before the colours and the reading scheme. Equal edge lengths ensure a bend. The group recovered acts on the sites and may include permutations induced by improper isometries. The bound counts readings. The choice of nearby shape is existential. Energy, dynamics, experimental precision, extra exact constraints and multiply connected graphs require further work.

| Result | Lean source |
| --- | --- |
| Keep exact lengths while breaking a line or a distance tie | [Bend](../../../TetraStereo/Combinatorics/UniversalRingFlexBend.lean) |
| Propagate a bend and obtain distinct sets of row entries | [Prepare](../../../TetraStereo/Combinatorics/UniversalRingFlexPrepare.lean) and [Chords](../../../TetraStereo/Combinatorics/UniversalRingFlexChords.lean) |
| Guarantee all needed copies near an irregular centre, including the anonymous reconstruction | [Window](../../../TetraStereo/Combinatorics/UniversalRingFlexWindow.lean) |
| General upper bound by rounding up exponents | [Result](../../../TetraStereo/Combinatorics/UniversalRingFlexResult.lean) |
| Factor-pair schedules, generation of missing rotations and exact geometric recovery | [SquareAll](../../../TetraStereo/Combinatorics/UniversalRingFlexSquareAll.lean), [Nine](../../../TetraStereo/Combinatorics/UniversalRingFlexNine.lean), [Generate](../../../TetraStereo/Combinatorics/UniversalRingFlexGenerate.lean) and [Optimal](../../../TetraStereo/Combinatorics/UniversalRingFlexOptimal.lean) |
| Realize every dihedral subgroup on the regular polygon | [Ink](../../../TetraStereo/Combinatorics/UniversalRingFlexInk.lean) |
| Equal-edge ambiguity at four sites and its resolution by paired vertex labels | [Four](../../../TetraStereo/Combinatorics/UniversalRingFlexFour.lean), [Label](../../../TetraStereo/Combinatorics/UniversalRingFlexLabel.lean) and [Contrast](../../../TetraStereo/Combinatorics/UniversalRingFlexContrast.lean) |
| Dual tests for the whole experiment and a finite sample | [Closure](../../../TetraStereo/Combinatorics/UniversalRingFlexClosure.lean), [Abelian](../../../TetraStereo/Combinatorics/UniversalRingFlexAbelian.lean) and [Lower](../../../TetraStereo/Combinatorics/UniversalRingFlexLower.lean) |
| Simultaneous representatives and finite coset compatibility | [Cyclic](../../../TetraStereo/Combinatorics/UniversalRingFlexCyclic.lean), [Helly](../../../TetraStereo/Combinatorics/UniversalRingFlexHelly.lean) and [Torsion](../../../TetraStereo/Combinatorics/UniversalRingFlexTorsion.lean) |

The five endpoints have the prefix `TetraStereo.Combinatorics.UniversalRingFlex` and suffixes `Abelian`, `Contrast`, `Nine`, `Sharp` and `Torsion`. Their union contains 155 project modules. The 38 new modules contain 205 kernel-only assertions. Consult [the bounded build instructions](../../BUILDING.md) before planning any builds. Typeset the standalone note with `tectonic fixed-length.tex` from this directory.
