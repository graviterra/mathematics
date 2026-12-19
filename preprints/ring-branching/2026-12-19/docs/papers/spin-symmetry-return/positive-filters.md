# The extra information in a tetrahedron's volume

Development note for [the spin-return project](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/spin-return/2026-12-18-v2/README.md). This extends the [lattice reconstruction](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/lattice-reconstruction.md). The claims below concern finite spin models with explicit exchange laws. Historical priority and comparison with a measured compound are outside this note.

## A failure of spectral identification

Consider four spin-half sites. The three squared base lengths in edge order $01,02,12$ are $u,v,w$. The fourth site is at the same squared distance $r$ from each base vertex. Set each undirected exchange equal to the corresponding squared distance, in model units. Write

$$
H=\sum_{i<j}J_{ij}\,\mathbf S_i\cdot\mathbf S_j,
\qquad \mathbf S_i\cdot\mathbf S_j=\tfrac12 P_{ij}-\tfrac14 I.
$$

The ordered exchange convention of the Lean network uses $J_{ij}/2$ in each direction and zero diagonal. The reflection $R=P_{01}$ exchanges two site labels. Spin components do not undergo an extra axial-vector transformation.

Set $r=6$, $a=1+3t^2$, $u=a-t$ and $v=w=a+t/2$. Over $|t|\le1$ all six exchanges are positive and the distances admit a noncoplanar Euclidean realization. For nonzero $t$, reversing $t$ changes the shape. This operation differs from reflecting one fixed tetrahedron in space.

| $t$ | Highest energy | Squared volume | Lowest energy | Ground dimension | Site-swap trace | Ground spin |
|---:|---:|---:|---:|---:|---:|:---|
| $-1$ | $15/2$ | $835/576$ | $-33/4$ | 1 | $-1$ | 0 |
| $-1/2$ | $93/16$ | $81/256$ | $-99/16$ | 4 | $2$ | 0 and 1 |
| $0$ | $21/4$ | $17/144$ | $-27/4$ | 3 | $3$ | 1 |
| $1/2$ | $93/16$ | $365/1152$ | $-99/16$ | 4 | $4$ | 0 and 1 |
| $1$ | $15/2$ | $93/64$ | $-33/4$ | 1 | $1$ | 0 |

The endpoints agree on every energy with its total spin and multiplicity. Even the entire collection of statistics $\operatorname{Tr}f(H,S^2)$ misses the difference. Their one-dimensional ground spaces carry opposite representations of the same swap. The first moment with the swap inserted gives

$$
\operatorname{Tr}(RH(t))-\operatorname{Tr}(RH(-t))=-12t.
$$

[MirrorSectors](../../../TetraStereo/Combinatorics/UniversalSpinMirrorSectors.lean) proves these spectral comparisons and the complete lower envelope from a six-row table. The [independent symbolic calculation](../../../validation/check_spin_mirror_family.py) constructs the 16-dimensional Pauli matrices, checks the orthogonal sector projectors, verifies every entry for symbolic $t$, and tests the three-site analogue. The table-to-operator step uses SymPy. No claim about a real exchange law follows from the geometry.

## A whole circle gives the same spectrum

Write $u=a+x$, $v=a+y$, $w=a+z$, where $x+y+z=0$. Hold $a,r$ and $q=x^2+y^2+z^2$ fixed. For a nonzero radius these equations describe a circle in a plane. Restrict to realizable lengths for the spatial interpretation.

Let $L=R P_{02}$, so that $R,RL,RL^2$ exchange the pairs $01,02,12$. Put

$$
P=\tfrac13(I+L+L^2),\qquad D=xR+yRL+zRL^2 .
$$

The equal-base Hamiltonian $H_0$ commutes with $L$ and $R$. The actual perturbation is $D/2$ because the scalar corrections cancel. The relation that makes the circle work is

$$D^2=\tfrac32 q(I-P),\qquad DP=PD=0.$$

Take two perturbations $D,D'$ on the circle. Away from opposite points, $P+D+D'$ is invertible and intertwines them. At the antipode use $W=I+4L-2L^2$ with inverse $(I+2L^2)/9$. The same transformation preserves every operator commuting with both generators, in particular total spin squared. It is an invertible similarity. Unitarity of the displayed change of basis is unnecessary.

The antipodal identity $WRW^{-1}=(2P-I)R$ explains the sign reversal on the complement of the rotation-fixed subspace. For the isosceles pair $R$ commutes with both Hamiltonians. A scalene base generally lacks that symmetry, so a reflection label cannot be assigned across the whole circle.

See [TriangleMap](../../../TetraStereo/Combinatorics/UniversalSpinTriangleMap.lean), [TriangleCentered](../../../TetraStereo/Combinatorics/UniversalSpinTriangleCentered.lean) and [TriangleCircle](../../../TetraStereo/Combinatorics/UniversalSpinTriangleCircle.lean). The last result holds in real algebras with the stipulated triangle relations and extends to ordered fields.

## How a spatial measurement recovers the missing information

Given the common $r$, the polarized level $E_{\rm pol}$ and unnormalized second moment $M_2=\operatorname{Tr}(H^2)$ give

$$
s=4E_{\rm pol}-3r=u+v+w,\qquad
b=M_2/3-3r^2=u^2+v^2+w^2 .
$$

The symbolic matrix checks establish these normalizations for general $u,v,w,r$. Lean takes the scalar expressions as inputs. With $d=V^2$ the squared ordinary tetrahedral volume, the three roots of

$$
X^3-sX^2+\tfrac12(s^2-b)X-r(s^2-2b)+144d
$$

are exactly $u,v,w$, with repetitions. The base area is constant on the circle. The varying part of $d$ supplies the missing product $uvw$. For any two realizable triples with the same $s,b,r$, equality of squared volumes is equivalent to equality of the unordered base triples. This identifies neither the labelling nor the handedness.

[MirrorCircle](../../../TetraStereo/Combinatorics/UniversalSpinMirrorCircle.lean) combines this inverse with the similarity for any triangle-invariant background as a function of the mean. [MirrorGeometry](../../../TetraStereo/Combinatorics/UniversalSpinMirrorGeometry.lean) connects the determinant formulas to three-dimensional poses. [MirrorInverse](../../../TetraStereo/Combinatorics/UniversalSpinMirrorInverse.lean) proves the cubic factorization and the permutation criterion.

## The reflection condition traces the curved boundary

For the scaled family set $m=2q/3$, $a=1+3m$, $r=6$, $0\le m\le 1$. Using the polarized energy $e$ and squared volume $d$, form

$$
m=\frac{4e-21}{9},\qquad
c=576\left[d-\frac{18(a^2-m)-a^3+3am/4}{144}\right].
$$

The determinant calculation yields $c=-4xyz$. The discriminant identity

$$
m^3-c^2=\frac{16}{27}(x-y)^2(y-z)^2(z-x)^2
$$

has two distinct consequences.

* **Realizability.** The exact region is $0\le m\le1$ and $c^2\le m^3$. [MirrorInterior](../../../TetraStereo/Combinatorics/UniversalSpinMirrorInterior.lean) proves sufficiency by solving $z(3m-4z^2)=c$ on a bounded interval, constructing the two remaining roots and proving positive Gram minors. Every accepted point has a noncoplanar representative.
* **Symmetry.** Equality $c^2=m^3$ means at least two base lengths coincide. The base admits an exchange of two vertices fixing the other two sites. At the origin all three choices work. The curve is the repeated-edge part of the boundary, with the cut at $m=1$ coming from the chosen range. For the ordered isosceles family $v=w$ the exchange is specifically $01$. Recovering an unordered triple alone cannot identify the exchanged labels.

On that branch, $e$ is the largest energy of the table, $m=t^2$ and $c=t^3$. Hence a **single** measured pair recovers $t=c/m$ when $m>0$, and $t=0$ at the cusp. The odd singlet minimizes for $c\le-1/8$, the triplet for $-1/8\le c\le1/8$, and the even singlet for $c\ge1/8$. At either threshold both adjacent rows survive. Lean proves separate counterexamples to recovery from just $e$ or just $d$. This tests these two particular readings, without asserting a minimum over arbitrary sensors.

There is also a useful check on the paired experiment. Squared volumes differ by $t^3/288$ between $t$ and $-t$. The cube of the first swap-weighted moment difference is $-497664$ times that volume difference.

[MirrorVolume](../../../TetraStereo/Combinatorics/UniversalSpinMirrorVolume.lean), [MirrorReadout](../../../TetraStereo/Combinatorics/UniversalSpinMirrorReadout.lean) and [MirrorCusp](../../../TetraStereo/Combinatorics/UniversalSpinMirrorCusp.lean) contain the proofs. [MirrorMeter](../../../TetraStereo/Combinatorics/UniversalSpinMirrorMeter.lean) gives two exact rational procedures. Its kernel replays cover the table above and negative controls. For example, at $e=15/2$ and $d=209/144$ the full spatial test succeeds while every row of the reflection test fails. A scalene realization lies between the two equal-edge cases. The same $e$ paired with $17/144$ fails even the full spatial test.

## A general return query without supplied energies

The second route works for arbitrary finite spin-half networks. For a Hermitian $H$ of dimension $n$, let $T=EI-H$ and $m_k=\operatorname{Tr}(T^k)$. At a proposed real $E$, seek real $a_0,\ldots,a_{n-1}$ satisfying

$$
a_0=1,\quad a_j\ge0,\quad \sum_j a_jm_j\ne0,\qquad
\sum_j a_jm_{i+1+j}=0\quad(0\le i<n).
$$

The zero-dimensional case has no solution. In positive dimension the conditions amount to linear equalities and inequalities at fixed data, with a nonzero test. The annihilator theorem gives $T p(T)=0$ for $p(X)=\sum_j a_j X^j$. The nonzero mass excludes an absent level. Since $p(x)>0$ for $x>0$, no eigenvalue of $H$ lies below $E$. Conversely at the minimum, multiply $1+X/(\lambda-E)$ over the strictly higher levels. All ties are retained, and every successful filter gives the same ground projector. Inserting a commuting site action into the moments reads its trace on the whole space at the minimum.

The joint test uses the kernel of $-(EI-H)^2-(sI-S^2)^2$ with $s=S(S+1)$. The zero space is the intersection of the requested subspaces. This sum-of-squares argument works for any finite collection of Hermitian constraints, even if they do not commute.

| Proof stage | Scope |
|---|---|
| [Positive filter](../../../TetraStereo/Combinatorics/UniversalSpinPositive.lean) and [rows](../../../TetraStereo/Combinatorics/UniversalSpinPositiveRows.lean) | Ground energy and trace equivalences. The real-valued formula uses real twisted moments. |
| [Joint kernel](../../../TetraStereo/Combinatorics/UniversalSpinSquareKernel.lean) and [dimension](../../../TetraStereo/Combinatorics/UniversalSpinPositiveJoint.lean) | Count a joint level, including absence. |
| [Minimum](../../../TetraStereo/Combinatorics/UniversalSpinPositiveMinimum.lean) and [return](../../../TetraStereo/Combinatorics/UniversalSpinPositiveReturn.lean) | Eliminate energies, dimensions and the separating character value. Check invariance of all three ordered exchange tables for a supplied list covering the finite group. |
| [Valence](../../../TetraStereo/Combinatorics/UniversalSpinValence.lean) and [molecular query](../../../TetraStereo/Combinatorics/UniversalSpinMolecule.lean) | After successful certified parsing, the source decision accepts exactly a supported job with one common state satisfying the original constraints and the return. The fixed-placement replay has a separate output-membership theorem. |

The target spin must occupy the entire ground space at both ends and be absent in the middle. Different ground representations include a change of dimension. The mirror example has equal endpoint dimensions. The source query accepts three supplied laws on **one** placement and allocation. The moving-tetrahedron experiment evaluates separate geometries and is not a replay of that molecular query. The parser does not choose active spins or infer interaction laws.

## Where the ingredients came from

The earlier [mathematics release](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/spin-return/2026-12-18-v2/TetraStereo/Combinatorics/UniversalSpinNetwork.lean) already characterizes the return by scalar data. Two techniques suggested how to turn that statement into a formula. A [positive-moment argument](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/arithmetic/notes/86-positive-moments.md) suggested selecting extremal support with a polynomial. Here the coefficients themselves enforce the direction of the energy inequality. The [ring-readings compiler](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/ring-readings/2026-12-16/lean/TetraStereo/Combinatorics/UniversalQuantified.lean) can hide an entire block of witness variables while retaining the molecular parameters.

On the chemistry side the decisive reusable results were the [anchored Gram determinant](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/TetraStereo/Combinatorics/UniversalFlipLiftGram.lean) and [Euclidean realization](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/TetraStereo/Combinatorics/UniversalFlipLiftRealize.lean). They turn a scalar discriminant into an exact statement about spatial poses. The development checkout's [shared valence observations](../../../TetraStereo/Combinatorics/UniversalMolValenceEvidence.lean) supply the common state for the return query.

## Verification and limits

Run `python3 -B validation/check_spin_mirror_family.py` with SymPy from the repository root. The script uses exact arithmetic. In its filter checks the candidate energy comes from the independently checked sector table. The coefficient solve then uses shifted traces alone. A proposed absent energy passes the residuals but has zero mass. A proposed excited level fails coefficient positivity. The spin-rank cross-check uses Casimir interpolation.

[Tables](../../../TetraStereo/Combinatorics/UniversalSpinTables.lean) proves equivalence of cached rational trace recurrences to the symbolic moments. A bounded Lean evaluation compared orders 0 through 31 at $t=\pm1$, $E=-33/4$. All 32 ordinary shifted traces agreed. With the swap inserted, all 31 positive orders differed. At order one the ordinary value was $-132$ and the swap values were $-84$ at $+1$ and $-96$ at $-1$. The sign relative to the earlier moment formula reverses because the shift uses $EI-H$.

This cache stores a row indexed by permutations for each order and uses linear lookup. It remains factorial in sites. The full symbolic molecular decision still expands expression trees and performs real quantifier elimination. Only the smaller exact tests and the rational moment evaluation have been exercised here. No molecular-scale timing or experimental validation is implied. For Lean checks follow the [bounded build rules](../../BUILDING.md).
