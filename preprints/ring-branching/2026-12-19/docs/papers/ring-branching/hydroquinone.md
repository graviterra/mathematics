# When two hydroquinone conformers reveal more than either alone

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

[Explore hydroquinone](hydroquinone.html) · [Rotate the original eight-site witness](eight-witness.html) · [Molecular coordinates](../../../assets/ring-chemistry/hydroquinone.sdf) · [Earlier theorem for arbitrary networks](network.md)

## An experiment with two kinds of answers

Take hydroquinone, benzene-1,4-diol, with exactly two carbon-13 labels. Compare two possible placements of those labels. One labels the two carbons bearing the hydroxyl groups, positions 1 and 4. The other labels both ring neighbours of position 1, positions 2 and 6. Every other carbon is carbon-12 in the model.

Can an isotope-preserving correspondence reproduce the effect of exchanging the two ends of the molecule? Ask separately for cis and trans. Then require **one correspondence to work in both**.

| Hidden positions | Cis alone | Trans alone | Same correspondence for both |
| --- | --- | --- | --- |
| 1,4 | Yes | Yes | Yes |
| 2,6 | Yes | Yes | No |

With the 2,6 marking the identity works on cis. On trans the reflection exchanging the two sides of the ring works instead. Neither can replace the other. All separate yes/no comparisons, including those using other relabellings of the planar conformers, give the same answers for the two markings. A single shared comparison distinguishes them.

Here the objects being matched are labelled tables of squared distances. The observer can address sites and ask whether a marking-preserving permutation exists. A positive answer reveals no witness. Neither the positions of the isotopes nor the list of matching permutations is provided. The question concerns how an unknown marking affects which copies match. It is quite possible to distinguish the **shapes** cis and trans separately. The hidden quantity is the group of permutations of the chemical graph preserving the marking. Equality of that group does not generally identify an arbitrary marking.

## Chemical setting

You et al. [spatially separated cis and trans hydroquinone in a molecular beam](https://doi.org/10.1021/acs.jpca.7b10431) using a Stark deflector. Pitsevich and Malevich [studied their torsional symmetry and tunnelling](https://doi.org/10.1016/j.jms.2024.111937), including the two equivalent configurations of each conformer. The cis and trans conformers and their symmetries have experimental and theoretical precedent. The positional isotope comparison here is a proposed mathematical experiment. No experiment comparing these two labelled specimens is reported here.

The ideal model has six carbons, six explicit hydrogens and two oxygens. The two alternating bond assignments on the aromatic ring each give bond-order sums 4, 1 and 2 at C, H and O, respectively. All aromatic edges carry one common label for permutation tests. Geometry is isotope-independent.

The fixed lengths are 1.40 Å for C–C, 1.08 Å for C–H, 1.39 Å for C–O and 0.96 Å for O–H. The angle cosines at carbon and oxygen are −1/2 and −1/3 respectively.

These are ideal values. For scale, see the calculated geometry in [Omare et al., Figure 8, page 21](https://www.acapublishing.com/dosyalar/baski/JANSET_2021_194.pdf#page=5). The model imposes all 14 bonded distances and all 20 angles between incident bonds. It has no energy function.

**The scaffold follows from these local data.** The proof bounds the three opposite-carbon distances from both sides. It then registers the ring by a Euclidean isometry and fixes the two oxygens and four aromatic hydrogens by their distances to three ring sites. Only the hydroxyl hydrogens remain free. In ångströms their coordinates are

$$
(\pm 3.11,y_\pm,z_\pm),\qquad
y_\pm^2+z_\pm^2=0.8192 .
$$

Conversely every such pair satisfies the local equations. The ring plane is $z=0$. Requiring both OH hydrogens to lie in that plane selects exactly the two planar shapes up to relabelling. This last restriction matters.

## What information does a second pose supply?

The graph determines four permutations. Write $A$ for exchanging the upper and lower flanks, $B$ for exchanging the two ends, and $AB$ for doing both. The full group is $K=\{1,A,B,AB\}$. The 1,4 marking retains $K$. The 2,6 marking retains $\{1,A\}$. The permutations count actions on sites. For example reflection in a planar molecule's plane fixes every site and induces just the identity.

For an individual squared-distance table $E$ let $S_E$ consist of the elements of $K$ preserving it. The following conditions are exact over the entire two-circle model.

| Operation belongs to $S_E$ | Necessary and sufficient condition |
| --- | --- |
| $A$ | $y_-=y_+=0$ |
| $B$ | $y_-=y_+$ |
| $AB$ | $y_-=-y_+$ |

Consequently one shape and all of its graph relabellings suffice to recover the group for every supported marking exactly when $|z_-|\ne |z_+|$. At equal heights in absolute value at least one exchange survives. In the planar pair the two stabilizers are $\{1,B\}$ and $\{1,AB\}$. Their intersection is trivial.

For any candidate $g\in K$ the shared question asks whether some allowed $h$ reproduces the action of $g$ on both tables. Then $hg^{-1}$ must lie in the intersection. It follows that $h=g$. Testing each candidate recovers the entire marking-preserving subgroup. Two counts should be kept separate. Two **shapes** suffice. Several labelled copies or queries can be used for each shape. This argument also applies to distorted tables, provided the two specified exchange symmetries survive separately and each is broken by the other table.

There is a strong converse. From **every** admissible placement one can move either OH hydrogen by an arbitrarily small amount while keeping the other 13 atoms, every bond length and every bond angle fixed. The new shape can have unequal absolute heights and permit ordinary recovery. More generally, with lengths alone and at least four distinct sites, a single terminal atom suffices for ordinary recovery in every full relative neighbourhood. A small motion on its bond sphere can avoid a finite collection of planes. A strict need for two shapes over the whole length-only neighbourhood therefore fails for this molecule.

## A contact that tolerates errors

For each proposed correspondence, take the distance from the hydroxyl hydrogen at C1 to the ring hydrogen at C2 after relabelling. Call it near below 2.90 Å and far otherwise. The planar model gives approximately 2.24523 and 3.58005 Å. With $d$ in Å and $y_+$ the right-hand transverse coordinate, $d^2=8.9289-2.48\sqrt{3}\,y_+$ for the original address.

| Address | Cis | Trans |
| --- | --- | --- |
| Identity | Near | Near |
| $A$ | Far | Far |
| $B$ | Near | Far |
| $AB$ | Far | Near |

One distance per address per shape suffices. Across four addresses the probes involve four distinct H···H pairs per shape. Independent errors of up to **0.60 Å** in the planar distances preserve every word. The four words distinguish the four candidate permutations. Thus asking whether an allowed permutation has the requested word returns exactly the same bit as the joint full-table test. The contacts themselves carry no isotope information.

### The distinction persists on asymmetric shapes

Now record all four contacts, with a 1 for near and a 0 for far. Keep the four patterns in which each OH hydrogen has one near and one far ring hydrogen at its own end. This binary table has an exchange symmetry even when the full distance table has none.

* If both $|y_\pm|\ge 0.50$ Å, independent errors of up to 0.20 Å preserve the contact table determined by the signs. The bound is sufficient. It includes the endpoints.
* Across all four patterns, every separate comparison agrees for the two isotope markings. A single pattern and all its copies fail even under shared tests. One pattern with the same side selected at the two ends and one with opposite sides recover every supported marking's group.
* Every one of these patterns occurs on a shape whose **full** distances already suffice for ordinary recovery. Arbitrarily close to each planar placement either OH hydrogen can move to produce such a case, with the original contact pattern retained even under 0.10 Å error.

For a concrete example rotate OH at C1 by 45° from each planar pose and leave OH at C4 unchanged. The right pair of distances becomes approximately 2.486 and 3.417 Å. The left pair retains its planar values. The two exact tables have lost their nontrivial graph symmetries. The two contact tables retain *different* symmetries. This is a way to localize where ambiguity enters a measurement.

Now tilt **both** hydroxyls by 45° so that both hydrogens have $z=0.64$ Å and each has $|y|=0.64$ Å. Compare the equal-sign choice with the opposite-sign choice. The exact two-shape effect returns in three dimensions. This pair is a geometric witness. Neither tilted example is asserted to be an energy minimum.

## A numerical check away from the ideal coordinates

The [standalone check](contacts.py) starts from the unlabelled SMILES `Oc1ccc(O)cc1`. RDKit 2025.09.6 generated 64 ETKDGv3 embeddings with seed 101682 and minimized each with MMFF94s, with no geometric constraints. It enumerated the graph automorphisms and compared all 91 interatomic distances for every candidate. The tolerance for a permuted distance table was $10^{-5}$ Å. Run `python3 contacts.py` in a matching RDKit environment to reproduce the [results](../../../assets/ring-chemistry/contacts.json).

All 64 minimizations converged. The four patterns occurred 14, 14, 22 and 14 times in the order FNFN, FNNF, NFFN and NFNF. Every predicted exchange agreed with the numerical distance table. The smallest margin from 2.90 Å was 0.6276 Å. The largest range of any one covalent bond length was 0.00259 Å. This check permits bond relaxation. The counts describe the embedding procedure and carry no equilibrium population interpretation.

The [SDF](../../../assets/ring-chemistry/hydroquinone.sdf) contains twelve **ideal** structures. For each isotope placement and each planar conformer it includes the original, one OH tilted 45° and both OH groups tilted 45°. Retain explicit hydrogens and perceive aromaticity when importing the file. Its alternating bond orders are one Kekulé drawing. After round-trip through RDKit, all valences and label counts agreed, and the largest change in any pair distance due to decimal output was below $10^{-6}$ Å.

## Lean proof map

All entries below belong to the namespace `TetraStereo.Combinatorics.RingBoundary.Network`. Hydroquinone results live under `Quinol`. The proof uses exact real arithmetic. Neither RDKit nor the interactive viewers enter any proof.

| Result | Lean entry point |
| --- | --- |
| Composition, valence and the group forced by graph connectivity | [QuinolAuto](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolAuto.lean) · [QuinolInk](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolInk.lean) |
| All placements from local bond and angle equations | [chemistry_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolFrame.lean) · [intrinsic_planar](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolPlane.lean) |
| Entire two-torsion equivalence and exchange tests | [table_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolTorsion.lean) · [pair_iff and height_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolMask.lean) |
| Recovery from any relabelling-closed family | [ordinary_criterion and joint_criterion](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolRecovery.lean) |
| Exactly two planar families and the isotope example | [planar_two, sharp and isotope_test](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolPlanar.lean) |
| One-shape threshold and arbitrarily small changes at either end | [one_shape](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolThreshold.lean) · [tilt](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolTilt.lean) |
| Robust words and equality with the full query | [bits](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolContact.lean) · [contact_equals_full and isotope_contact](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolReadout.lean) |
| Exchange symmetries for arbitrary tables | [exchange_window](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolExchange.lean) |
| Binary panels, angular range and asymmetric realizations | [panel_sharp](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolPanel.lean) · [sector_pair](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolBand.lean) · [from_planar and each_panel](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolPersistence.lean) |
| Explicit 45° witnesses including the two nonplanar matching tests | [balanced_pair, demo_full and demo_contacts](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuinolExample.lean) |
| General obstruction with a terminal atom | [Leaf.reconstruction](../../../TetraStereo/Combinatorics/UniversalRingNetworkLeaf.lean) · [Leaf.identifies and two_neighbours](../../../TetraStereo/Combinatorics/UniversalRingNetworkLeafIdentify.lean) |

### Why a degree-four framework is insufficient chemical evidence

A second eight-site example uses the graph $K_{4,4}$ with all 16 edges fixed. Two [nonisomorphic edge colourings](../../../TetraStereo/Combinatorics/UniversalRingNetworkGridGroup.lean) have two edges of each colour at every site. In every sufficiently small [crossing-free window](../../../TetraStereo/Combinatorics/UniversalRingNetworkGridEmbed.lean), all single-shape tests agree and [two shapes distinguish them](../../../TetraStereo/Combinatorics/UniversalRingNetworkGridPair.lean). This is a local theorem in the central cell. [The geometric constraint](../../../TetraStereo/Combinatorics/UniversalRingNetworkGridLock.lean) forces one side of four sites onto a line. This prevents interpreting the construction as ordinary tetrahedral carbon chemistry.
