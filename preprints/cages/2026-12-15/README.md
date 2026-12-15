# When every small set of ring orientations fits

**Private research edition · 15 December 2026** · [Read the expanded PDF](paper.pdf) · [Stereolib study](../) · [Family 010](../../../families/010/)

For the 21-carbon example, how many spatial realizations survive each repair? Identify two labelled embeddings if one is a translation and proper rotation of the other. There are 88 unrestricted classes. Prescribing the five turns leaves none. Removing just one prescription leaves **2, 4, 4, 4 or 2** classes, in order.

- The [orbit calculation](../../../formalizations/lean/TetraStereo/Combinatorics/HexagonOrbit.lean#L98-L110) counts these classes. The [recorded example](../../../verification/data/cages.json) is a separate finite check.
- The [graph algorithm](../../../formalizations/lean/TetraStereo/Combinatorics/HexagonCageComponent.lean) requires a connected component of at least two six-cycles, linked by shared paths of at least two bonds, that covers every carbon site. The final test still checks extra edges. These are model assumptions.
- The [proof entry point](../../../formalizations/lean/TetraStereo/Combinatorics/HexagonCageResults.lean) checks 38 declarations. The [verification guide](../../../verification/) distinguishes the supplied Lean record from the Python replays in this edition.

For citations, give the printed paper title, family 010 and this edition date. The PDF is the standalone research note from the 14 December cage study. See [credits](../../../METHODOLOGY.md) and [edition history](../../../HISTORY.md).
