# What is real about resonance?

**Graviterra · TetraStereo · 17 December 2026**

[Illustrated note](resonance.pdf) · [Editable source](resonance.html) · [Lean proofs](lean/TetraStereo/Combinatorics/) · [Verification guide](BUILDING.md)

A carbon framework, a spin state on that framework and a list of drawings used to express that state are three different things. Benzene lets us keep the first two fixed while changing the third.

[Esselman and colleagues](https://doi.org/10.1021/jacs.3c03109) obtained a semi-experimental equilibrium structure with six equivalent C–C lengths of 1.3913(1) Å. That distance constrains models of the molecule. It cannot decide which spin expansion was used. The [IUPAC Gold Book](https://goldbook.iupac.org/terms/view/R05326/pdf) distinguishes the representation of the electronic structure from the delocalization phenomenon also called resonance. Individual drawings label terms of a calculation. Interpreting them as successive molecular configurations would need separate dynamical evidence.

## The six-site test

Keep one spin on each carbon in a common orbital description. Number sites 0 to 5 around the ring. Orient singlets from even to odd sites. Both Kekulé pairings $K_1,K_2$ use only ring edges. Each Dewar pairing $D_i$ couples one pair of opposite sites, and the Claus pairing $C$ couples three. These are all six matchings between the two sublattices. The [parsed input](lean/TetraStereo/Combinatorics/UniversalMolResonanceBenzene.lean) permits exactly the two Kekulé bond allocations. The extended spin pairs leave the molecular graph unchanged. [Graovac et al., Fig. 1](https://hrcak.srce.hr/file/23#page=1) illustrate this distinction.

With this sign convention,

$$K_1+K_2+C=D_1+D_2+D_3.$$

The equality holds at **every spin amplitude**. Applying the same linear map to all six vectors preserves the identity. Optimizing different orbitals for each term would require a new check.

* The [signed example](lean/TetraStereo/Combinatorics/UniversalMolResonanceSigned.lean) expresses $K_1$ as $D_1+D_2+D_3-K_2-C$. A left spin string is *common* if every active term assigns it the same right string. The single term has eight common left strings and the five-term expression has two. No inspection of the state can identify which of these lists was used.
* The [full coefficient theorem](lean/TetraStereo/Combinatorics/UniversalMolResonanceBenzeneKernel.lean) proves that every equality arises by adding the same real number to the two Kekulé and the Claus coefficients and subtracting it from each Dewar coefficient. The nine configurations with one marked bit on each side each select one even and one odd permutation. Their nine coefficient sums determine everything except this one parameter.
* Within **any fixed proper subset**, coefficients of an exact vector are unique. This includes the usual five Rumer functions and the two ring-edge matchings. In the redundant list, a state with equal Kekulé coefficients even has an expression with both Kekulé coefficients zero. This freedom leaves every observable of the state unchanged.

## Why a larger ring can have less ambiguity

For a bipartite graph in which every nonempty induced subgraph has a vertex of degree at most two, each permitted perfect matching has a spin configuration compatible with that matching alone. The condition is called **2-degeneracy**. It holds for a connected graph with maximum degree three and at least one site of smaller degree.

Fix a matching and contract each matched pair. Direct each alternative edge from the pair containing its right endpoint to the pair containing its left endpoint. At each deletion a remaining endpoint with degree at most two has at most one alternative. Colour the pairs in reverse deletion order, giving the restored pair the opposite bit from that alternative if it exists. Every competing matching preserving these bits would have to fix the restored pair. Repeating the argument forces every pair to be fixed. The corresponding amplitude reads one coefficient times a known sign and a common normalization factor.

[Isolation](lean/TetraStereo/Combinatorics/UniversalMolResonanceIsolate.lean) · [Graph criterion](lean/TetraStereo/Combinatorics/UniversalMolResonanceIsolateGraph.lean) · [Different signed lists](lean/TetraStereo/Combinatorics/UniversalMolResonanceIsolateSupport.lean)

The [benzo[a]coronene certificate](lean/TetraStereo/Combinatorics/UniversalMolResonanceIsolateBenzo.lean) checks this criterion against the aromatic edges of a [source cross-checked with NIST](lean/TetraStereo/Combinatorics/UniversalMolValenceBenzoMap.lean). Even the pattern of zeros of all spin amplitudes identifies the active ring-edge drawings if duplicates have been combined. The executable [enumeration](lean/TetraStereo/Combinatorics/UniversalMolValenceBenzoSource.lean) counts 34 placements. This count is a runtime check. The kernel proof of identifiability is independent of that count.

### A different question with less information

If nonzero real coefficients all have the same sign, the most probable strings on the left sites coincide with the common strings. [The decoder](lean/TetraStereo/Combinatorics/UniversalMolValenceSpinModes.lean) recovers those strings using exact comparisons of selected two-site mismatch probabilities with one half. For benzo[a]coronene, [28 out of 91 pairs suffice](lean/TetraStereo/Combinatorics/UniversalMolValenceBenzoPanel.lean). Two triples with [identical overlap matrices](lean/TetraStereo/Combinatorics/UniversalMolResonanceBenzo.lean) have [four versus eight maximizing strings](lean/TetraStereo/Combinatorics/UniversalMolValenceBenzoTriples.lean). These are comparisons of exact expectations, with no claim of a finite experimental shot count.

## Context and limits

[Beach and Sandvik, §§III and V](https://arxiv.org/pdf/cond-mat/0605103#page=5) describe the overcomplete bipartite singlet basis and loop overlaps. [Chayes, Chayes and Kivelson, Theorem B](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/v_old_publications_folder/rvb.pdf) and [Wildeboer and Seidel](https://arxiv.org/abs/1101.1621) give important precedents for nearest-neighbor independence. The directed colouring step is related to [Aboulker and Aubian](https://arxiv.org/pdf/2109.01600#page=3) and [Werby’s permutation argument](https://hexagonmath.org/pdf/2612.01574v1#page=5). The proofs here use an explicit elimination order. We make no historical priority claim.

The mathematics describes fixed-site oriented spin products with real coefficients. It does not calculate benzene’s ground state, quantify aromatic stabilization, or infer electronic populations from a bond length. Ionic configurations, orbital relaxation and calibration of an effective model lie outside these results.

[Checksums](SHA256SUMS) · [Software license](lean/LICENSE) · [Graviterra Mathematics citation and licenses](../../../CITATION.md)
