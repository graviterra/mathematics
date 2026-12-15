# 007 · Information loss in molecular representations

**Can two records that rule each other out turn into exactly the same molecular string?** Imagine a cage with three double bonds, A, B and C. Follow the same-side attachments out through B and back through C. You either return to the bridgehead you started from or reach its twin. Even if nobody has measured A or assigned any of the four bridgehead hands, those two answers are incompatible.

[Compare the two deposited records](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/data/alkene-theta/partial-exchange.tsv) · [Read the study](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/partial-ring-stereochemistry.md)

## What disappears?

The two Standard InChI records of this C₄₆H₇₆ cage differ by one sign in their double-bond layer. Each allows exactly **20 of the 40 complete graph configurations**, with no overlap. Both give the same canonical isomeric SMILES after ordinary InChI import in RDKit 2025.09.6 with InChI 1.07.3, even with newer stereo perception.

The important measurement is which possibilities the conversion adds. Give each of seven sites two settings and an unspecified state. Grouping the resulting 2,187 records by the allowed bridgehead exchanges leaves 621 observations. They describe 540 distinct sets of possible completions.

| After ordinary import, canonical SMILES export and readback with newer perception | Observations |
|---|---:|
| Same full identifier | 504 |
| Changed identifier, same possible configurations | 81 |
| Twice as many possible configurations | 36 |

All 40 complete records survived. Testing only those would have missed every loss.

## What can be checked?

**Lean.** The [two finite theorems](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/AlkeneNetworkSwitching.lean#L139-L157) count the complete orbits and prove the disjoint 20–20 partition. These are graph classes. Whether each can be physically realized remains open.

**Computation.** The [recovery tool](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/tools/ring_alkene_exchange.py) tries candidate assignments against the retained **full Standard InChI**. It preserves unspecified sites. The [exhaustive replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_partial_cage_exchange.py) recovered all 621 identifiers through repaired directional SMILES with newer perception. The merged string alone cannot identify which record was supplied.

**Earlier work.** [O’Boyle’s study of SMILES and InChI](https://link.springer.com/article/10.1186/1758-2946-4-22) documented losses involving unknown ring geometry. This example measures the loss by comparing complete configuration sets. [Literature comparison L07](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/L.md#l07)

## Next test

Repeat all 621 conversions on a second toolkit. Regenerate the identifier immediately after import and again after SMILES readback. Do the same 36 observations acquire extra possibilities at import?

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
