# 006 · Configuration spaces and stereochemical completeness

**What must a molecular name distinguish?** Number the two chlorine atoms in dichlorofluoromethane. Reversing the tetrahedron gives two drawings, but exchanging the chlorine labels identifies them. Give one chlorine mass number 35 and the other 37. The exchange is no longer permitted. The [chlorine isotope control](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/RING_STATUS.md#testing-an-encoding-against-allowed-motions) now gives R and S in RDKit 2025.09.6.

## One correspondence for the whole molecule

Fix a finite constitution G and specify the permitted labelled realizations X. State which isotope, bond and site labels must survive an exchange. Let A be the group of permitted atom permutations acting continuously on X with continuous inverses. The set of configurations in this model is

```math
\mathcal C(G) = \pi_0(X)/A.
```

First group realizations joined by continuous allowed motions. Then identify these path components under a **single** permitted permutation of the entire molecule. Using a different exchange for each observation could identify incompatible structures.

## How to challenge a proposed encoding

Search for a pair of different configurations receiving the same code, or one configuration receiving two different codes. An exact encoding of the chosen classes must avoid both failures.

[The Lean reduction](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ConfigurationSpaceCells.lean#L84-L120) assumes a finite partition into nonempty connected cells. Join cells when one contains an allowed point in the closure of the other. Graph reachability then detects connected components. With local path connectedness, `motion_mod_relabelling_iff` tests the target under permitted relabellings. Approaching the same forbidden planar shape from opposite sides creates no edge in this graph.

For effective polynomial constraints over real algebraic numbers, [Basu, Pollack and Roy](https://arxiv.org/pdf/math/0603248#page=24) supply component algorithms. If code equality and relabellings are also effectively semialgebraic, a written argument uses real quantifier elimination to test both failures. This establishes decidability in principle. Choosing chemically appropriate motions and computing experimental time scales are separate questions.

## A check on partial observations

Across 36 constitutions, a [spiro replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_spiro_canonical_orbits.py) distinguished 471 records but only 470 sets of possible completions. On one five-ring skeleton, opposite local hands at adjacent sites or at sites two steps apart permit the same six complete configurations. This finite test concerns partial information under graph symmetries. The [archive](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/shared-junctions.zip) also contains the Lean audit records.

**Next test.** For a signed volume v with |v| ≥ t, hold t fixed along every motion. With no exchange available, the scalar model must allow passage between opposite signs at t = 0 and forbid it at every positive t. A test that varies t en route will miss the obstruction.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
