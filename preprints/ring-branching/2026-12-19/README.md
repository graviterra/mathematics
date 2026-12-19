# Which symmetries survive when a ring changes shape?

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

Research manuscripts and Lean proofs · 19 December 2026 · Not peer reviewed

[**Read the survival criterion**](docs/papers/ring-branching/survival.md) · [**Lean theorem**](TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L174) · [**Download the reproduction archive**](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/ring-branching/2026-12-19/reproduction.zip)

Consider a ring with every bond length fixed. Can its contact map keep all its symmetries as the three-dimensional structure loses every nonidentity symmetry of the bond graph?

For any finite network, record the complete squared distances and which pairs of readings agree. The polynomial identities of those records determine **every observation group attainable after geometric symmetry breaking**. The same identities tell us which symmetries must survive. The criterion applies to arbitrary fused and bridged systems. It can also rule out the requested deformation.

## The test

Use all legal placements near a reference. Take the identity ideal $J$ of their joint records before imposing any symmetry requirement. For each unwanted graph permutation $g$, take the sum of squared changes it makes to the squared-distance table. Multiply these sums to obtain $\Delta$. It is nonzero precisely where every required geometric symmetry has been broken.

The equality indicators give a polynomial $c$ equal to 1 exactly when the desired observation symmetries hold, and 0 otherwise. We can require the observed group to be exactly a specified group or allow extra symmetries.

| Question | Exact test |
| --- | --- |
| Is the geometric loss possible? | $\Delta\notin J$ |
| Can the observation retain those symmetries? | $\Delta c\notin J$ |
| Must it retain them on every sufficiently close such placement, with at least one loss in every neighborhood? | $\Delta\notin J$ and $\Delta(1-c)\in J$ |

At each legal placement the product $\Delta f$ vanishes precisely when the loss fails or the law $f=0$ holds. This gives the [ideal quotient theorem](TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L42). The [component criterion](TetraStereo/Combinatorics/UniversalRingNetworkSensorSurvival.lean#L37) explains why breaking each symmetry separately may fail to break them together.

The observation rule and legal family are fixed when forming $J$. Computing the ideal for an arbitrary instrument is a separate problem. An [executable formulation](TetraStereo/Combinatorics/UniversalRingNetworkSensorQueryPlacement.lean) covers rational threshold data and supported polynomial constraints. Geometric symmetry here means a permutation of the sites preserving the complete metric. Any reflection fixing every site individually acts trivially.

## A chemical example

![Idealized hydroquinone example with two planar conformers](assets/ring-network/hydroquinone.png)

Near a symmetric 14-atom hydroquinone reference with both hydroxyl hydrogens above the ring plane, a 2.90 Å cutoff has a sharp error boundary. Allow independent errors of radius $r$ on the ordered squared distances.

| Model | Trivial graph-compatible metric symmetry and four retained contact symmetries are possible exactly for |
| --- | --- |
| 14 fixed lengths | $0\le r\le 0.3127$ Å² |
| 14 fixed lengths and 20 fixed angles | $0\le r<0.3127$ Å² |

At equality, four critical distances must all decrease. With fixed angles the sum of two squared distances at each hydroxyl end is exactly 16.1946 Å². The [formal proof](TetraStereo/Combinatorics/UniversalRingNetworkSensorBoundary.lean#L53) includes an explicit motion for the lengths-only case. This is an ideal geometry with a specified sensor model. The illustration and the [two-conformer experiment](docs/papers/ring-branching/hydroquinone.md) concern a separate planar comparison.

## Follow the argument

| Study | What it establishes |
| --- | --- |
| [Tetrahedral volume, positive filters and spin](docs/papers/spin-symmetry-return/positive-filters.md) | Spectral data can agree while a symmetry-sensitive observable distinguishes configurations. |
| [Symmetry at a measurement boundary](docs/papers/spin-symmetry-return/ring-boundary.md) | How the number of merging labelled copies records symmetry. |
| [Reconstruction manuscript](ring-branching.pdf) · [Proof guide](docs/papers/ring-branching/README.md) | How joint comparisons recover site permutations without supplying the group beforehand. |
| [Fixed-length manuscript](fixed-length.pdf) · [Proof guide](docs/papers/ring-branching/fixed-length.md) | How length constraints change the required number of samples. |
| [Fused and bridged networks](docs/papers/ring-branching/network.md) | Why an eight-site framework requires two different deformations. |
| [Hydroquinone, contacts and markings](docs/papers/ring-branching/hydroquinone.md) | Which two-conformer comparisons distinguish hidden markings given the specified matching test. |
| [Survival and its sharp boundary](docs/papers/ring-branching/survival.md) | The joint ideal, simultaneous losses, analytic directions, error bounds and exact surviving groups. |

Open the [hydroquinone viewer](docs/papers/ring-branching/hydroquinone.html) or the [eight-site framework](docs/papers/ring-branching/eight-witness.html) in a browser after extracting the ZIP. The [SDF file](assets/ring-chemistry/hydroquinone.sdf) contains 12 ideal structures.

## Verification

The 633 project modules include 287 additions to Stereolib with 1,483 kernel-only assertions. The [inventory](verification/assertions.txt) separates these additions from shared prerequisites. The [assertion command](TetraStereo/KernelOnly.lean) allows only the standard logical principles recorded there. The bounded builds used Lean 4.28.0 with cached dependencies. See the [verification report](verification/README.md) and [bounded build instructions](docs/BUILDING.md).

The [symbolic spin calculation](validation/check_spin_mirror_family.py) and [RDKit comparison](docs/papers/ring-branching/contacts.py) are independent checks. The Lean theorems do not depend on them. The models establish no general claim about experimental accessibility, equilibrium populations, historical priority or completeness of chemical nomenclature.
