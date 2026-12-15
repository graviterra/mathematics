# 011 · One geometry for every ring

**What if a molecule has a million rings, and each seems possible in isolation?** Give each atom one position and use that position in every constraint mentioning it. Whether all the constraints can hold together is a precise question about real numbers. A single impossible combination can survive every pairwise test.

[Read the technical note](../../preprints/geometry/) · [Inspect the Lean statements](../../formalizations/lean/TetraStereo/Combinatorics/UniversalResults.lean) · [Download the coordinates](../../verification/data/cyclotetradecane.sdf)

## What can be decided

Give the solver a finite collection of Boolean combinations of polynomial sign tests with rational coefficients. The [join theorem](../../formalizations/lean/TetraStereo/Combinatorics/UniversalJoin.lean#L351) says its Boolean result is true exactly when one real assignment satisfies them all. A shared name must have one value everywhere. The carbon model has a [separate graph theorem](../../formalizations/lean/TetraStereo/Combinatorics/UniversalResults.lean#L30) with a full atom list, ordered hand requests and optional hydrogen completion.

To eliminate a coordinate, collect the constraints that use it. Replace their conjunction with the condition that *some* value works for them all. Untouched constraints stay in the system. This preserves exactly the possible values of the remaining coordinates. Real quantifier elimination is classical. The research question here is how to translate these geometric requests and prove that the program decides the intended model.

A measurement interval makes the order of the choices matter. If a length *t* lies between 1 and 2, every *t* admits an *x* with x² = t². No single *x* works for the whole interval. The [quantified solver](../../formalizations/lean/TetraStereo/Combinatorics/UniversalQuantified.lean) keeps the two questions separate.

## A fourteen-carbon test

Take a much narrower model. Follow alternating tetrahedral directions on a diamond lattice and fill the vacant carbon directions with hydrogens under the stated contact rules. After six sites, the [next admissible ring length is fourteen](../../formalizations/lean/TetraStereo/Combinatorics/UniversalDiamond.lean#L110). Every such fourteen-site walk with a valid completion has [central symmetry](../../formalizations/lean/TetraStereo/Combinatorics/UniversalSymmetry.lean#L128), including the hydrogen attachments.

[Johannes Dale’s 1963 study](https://doi.org/10.1039/JR9630000093) described the gap and the symmetric shape in a model construction. Here you can check the assumptions and inspect [integer coordinates for all 42 atoms](../../verification/data/cyclotetradecane.json).

## What remains

Decidability gives no practical time guarantee. The inputs specify the physics and the ligand order. The theorem cannot select a force field, guarantee stability or decide which chemical priority policy to use.

**Next test.** For a small ambiguous projection, vary the measurement intervals and compare the threshold for a common placement with the threshold when each measurement can have its own placement.

**[Which readings came from the same prime?](ARITHMETIC.md)** Eleven measurements on pairs of coordinates recover 31 directional products. The proof gives the sharp count for fixed tests on at most two coordinates.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
