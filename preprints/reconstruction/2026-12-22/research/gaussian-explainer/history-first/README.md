# Different histories, identical cuts

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Working proof • Signed Gaussian readings on a family of nonlinear Boolean transformations**

There is a way to let the arithmetic remember every instruction and still make every observable cut independent of the choice of instructions. It works on arbitrarily many bits with a fixed division into controls and data. A change of which bits may serve as controls is the main restriction.

For example, let $x$ be a control and $y,z$ data. Execute the following operations in order.

| Operation | Update |
|---|---|
| $A$ | $y\gets y+x$ |
| $B$ | $z\gets z+xy$ |
| $A$ | $y\gets y+x$ |
| $B$ | $z\gets z+xy$ |

All bit operations are modulo two. The net effect is $z\gets z+x$, since $x(y+x)+xy=x$. A single gate $C$ adds the control $x$ to the data bit $z$ with the same effect. The long and short executions have different arithmetic operators. Every cut of every signed output chart agrees between them, including the cuts of negative readings. The construction also handles partitions that agree although the full Boolean outputs differ.

**Scope.** This is a written reduction to the project's [binary linear independence theorem](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DEPTH.md) and [replication theorem](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REPLICATION.md). It does not require a represented seed for arbitrary Boolean permutations. Six Lean modules check the finite lemmas listed in §8. In §§6–7 we show why even arbitrarily rare controlled flips can obstruct a larger symmetry. At 15 controls, 16 positive readings can be independent even though each modified bit agrees with the original on 15 of every 16 inputs.

## 1. Start with a word

Take countably many bits of each of two types. Every instruction acts on finitely many bits and leaves the others unchanged. On a finite support $U$ with $k$ controls and $d$ data bits, use the group of maps

$$
 (x,y)\longmapsto (\sigma x,\ A_x y+f_x).
$$

Here $\sigma$ permutes and complements control wires and each $A_x$ is invertible over $\mathbb F_2$. The data translation $f_x$ is arbitrary. Composition and inversion have the same form. Elementary instructions suffice. Wire permutations and complements act on the controls. At any chosen control value, translations, swaps and elementary additions on data generate the indicated affine group by elimination. A controlled flip of a data bit is allowed with any Boolean control predicate. Conditional data additions also include the three-bit gate $z\gets z+xy$ with $x$ a control and $y$ data.

Include the three gates in the opening example as numbered instructions. Number the elementary instructions injectively by natural numbers. Keep the entire execution list $w$. Write $g_w$ for its Boolean endpoint. Assign instruction $a$ the integral matrix $M_a$ given by

$$
 Y'=Y+2X,\qquad X'=X+2(a+1)Y'.
$$

Both shears have determinant one and reduce to the identity modulo two. Start at $(1,1)$. For a nonempty execution the last instruction is read off from $\lfloor X'/Y'\rfloor=2(a+1)$ since $0<X<Y'$. Undo the two shears and repeat. The second coordinate grows strictly on every forward step. This recovers every finite word, including a pair of identical Boolean involutions. Positivity and primitivity imply that even the resulting **rational lines** are distinct.

Executing the Boolean inverse as a fresh instruction records a longer history. Deliberately undoing the arithmetic uses the inverse matrix. The construction is an action of the free monoid by invertible operators. It is not claimed to represent the Boolean group faithfully on histories.


### A general test using the return trip

Here is a statement that applies even to an unrestricted candidate construction. It does not depend on stars, the binary linear theorem or Gaussianity.

Fix one starting label $x$ in an orbit and one object $C$ consisting of its entire family of cuts. Each instruction acts on labels and acts injectively on cut objects. Assume every reachable label admits some word returning it to $x$. For example, reversible Boolean instructions with their Boolean inverses available have this property. **The arithmetic action of a return word can be different from the inverse of the outgoing arithmetic operator.**

The following conditions are equivalent.

1. Every word which returns $x$ to itself fixes $C$.
2. Transporting $C$ along a word gives a function only of the destination label, equivariant on that orbit.

Indeed, let words $p,q$ reach the same label. Append a common return word $u$. Both resulting words fix $C$, so

$
       T_u(T_p C)=C=T_u(T_q C).
$

Cancel the injective $T_u$. Define the cut at any reachable label using any path to it. Appending a word proves equivariance, and equivariance implies the loop condition. [Lean checks the equivalence and transport law](lean/TetraStereo/Combinatorics/HistoryLoops.lean). This applies once per orbit with a chosen starting family. It supplies no agreement between independently prescribed starting families on the same orbit.

Transported cuts therefore agree as subspaces, even if their implementing maps differ on individual vectors. Finite rational matrix constructions commute with simultaneous invertible rational transport. Any two paths with the same action on all relevant labels must agree on every generated test. If the block equations hold on the original list of occurrences, replacing any occurrences by other presentations of the same labels leaves their ranks and equations unchanged. This is a restriction on any proposed use of memory. It leaves room for history in constructing the operators and choosing the starting families.

## 2. What one observation sees

A chart occurrence is a raw word, a list of real loss times on its outputs, and a threshold for its eventual Gaussian score. At time $s$ the observable partition identifies inputs with identical outputs on all wires whose loss time is at least $s$. The observed label is this family of partitions. Keep zeros in the list, including the zeros on unused wires.

Use the following samples, which we call stars. Choose a control value $b$ and one data value $y_i$ for each control $i$. The sample $t$ consists of

* the entire main fiber $(b,y)$ for all data values $y$,
* a single satellite $(b+e_i,y_i)$ for each control $i$.

Let $V_t$ be the binary functions on that sample which are affine on the main fiber, with arbitrary satellite values, modulo common constants. Write the main function as $c+\ell(y)$. The coefficients in $V_t$ are $\ell$ and the corrections

$$
 \delta_i=F(b+e_i,y_i)+c+\ell(y_i).
$$

Thus $\dim V_t=d+k$. The input bits give its coordinate basis. Every allowed map takes stars bijectively to stars, affinely on the main fiber. Pullback is a linear isomorphism of their function spaces modulo constants.

**Partition lemma.** For a word and a choice of output controls $I$ and data $J$, the span of the selected outputs in $V_t$ equals

$$
 L_t(P)=\{F\in V_t:\ F\text{ is constant on each restricted cell of }P\}.
$$

Its dimension is $|I|+|J|$.

To prove this, use output coordinates on the main fiber. There the function must be affine in the visible data coordinates alone, since the full output data map is an affine bijection. Subtract that formula on the entire sample. Each satellite whose control is unselected matches a main point with the same visible data and controls. Its residual vanishes. The remaining satellites are isolated by the selected control indicators, each of which is constant on the main fiber and changes at its own satellite alone. These indicators supply arbitrary residuals. The same calculation proves independence of the selected columns modulo constants. The reverse inclusion follows from the definition of the partition.

Thus the sampled span can be recovered without knowing which execution produced the label. This is the step where the nonlinear action enters. Using only the linear derivative at one input would miss the satellite corrections.

## 3. Construct the signed flags before identifying occurrences

Use **every** sample as a separate linear block. Put

$$
 L_U=2^{k(1+d)}, \qquad D_U=\bigoplus_t V_t .
$$

There are $L_U$ stars. For every raw occurrence use in each $V_t$ the basis of the word's output functions on that star. Give output $i$ time $a_i/\sqrt{L_U}$ in each block. This defines a signed binary linear chain. At internal time $s$ its surviving subspace is

$$
 \bigoplus_t L_t(P_{s\sqrt{L_U}}).
$$

The construction gives one input to the binary linear theorem for each occurrence. There is no random choice of a preferred star. Equalities between two occurrences will be conclusions about flags in a common geometry.

Here are the precise inputs from the [seven-reading construction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md) in its [arbitrary fixed finite dimension](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DEPTH.md) and [harmonic version](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REPLICATION.md).

1. In any basis, signed times on the binary axes give the flag of the weighted sum of independent standard normal scores. Probabilities are ranks of threshold cuts, and joint upper tails are intersection ranks. Two chains have a common adapted basis, possibly in different orders. In that basis their covariance is the dot product of the weights. Zero scores have their literal cuts.
2. The resulting rational subspaces depend only on the upper-weight spans. Binary linear isomorphisms act on the flags and preserve all finite rational matrix ranks. Disjoint binary coordinate blocks satisfy the exact matrix product law. Replication with one fixed transport per copy for the entire test preserves the same ranks.
3. These are limiting statements. In brief, the arithmetic uses tensor slots of exterior powers over $\mathbb Z/2^N\mathbb Z$, with monomial bit scores $2\mathbf1_{i\in S}-1$ in a slot. Slot $j$ has weight $(jH_m)^{-1/2}$ with $H_m=\sum_{j=1}^m1/j$. The [lift estimate](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DIGITS.md) controls changes of integer representatives when $N/\sqrt{H_m}\to0$. Simultaneous depth selection controls torsion for fixed matrix tests on both sides. The [rational realization](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md) turns zero limiting distance into equality of the represented cuts. No finite ring stage is presumed to satisfy exact independence.

Consequently every occurrence on $U$ has a Gaussian score of variance $\sum_i a_i^2$ in bit units. Two time lists $a,c$ in the same chart have covariance $\sum_i a_i c_i$. The normalizations follow from the $L_U$ copies of each coefficient. For weights $+1$ and $-1$ on one wire the readings are $Z$ and $-Z$. A positive unit label selects two halves during its nontrivial interval. A negative unit label retains **all other wires** and hence pairs outcomes. This explains why the zero-weight complement must travel with the negative label.

If two raw occurrences give the same partition at every time, the partition lemma gives identical upper-weight spans at every time. The binary theorem therefore gives identical cuts at every real score threshold, including ties. In particular this holds for both signed totals on a block under an allowed internal controlled flip, with outside wires unchanged. The associated median overlaps for a nonempty block are exactly $1/2$.

## 4. Exact independence, replication and enlarging the support

For $S\subseteq U$, let $D_U(S)$ be the coordinate span of all pairs $(t,i)$ with $i\in S$, using the **input** basis. Restrict a sample to $S$ by keeping the control center on $S$ and the data coordinates in $S$ of the satellites indexed by controls in $S$.

A function of the local chart supported on $S$ is independent of outside data on the main fiber. A satellite for an outside control projects to a main point. Its correction is zero. The coefficients on $S$ are exactly those obtained on the restricted sample. The unused wires are the prescribed zero-time complement. This proves the block assertion simultaneously for every local word and every column. It extends to occurrences with identical padded partition chains by §3.

**Independence.** For disjoint supports $S,T$, the spaces $D_U(S)$ and $D_U(T)$ are disjoint coordinate blocks. Apply the binary theorem to any rational matrix constructions $E,F$ in the respective raw cuts. For the space of matrices with columns in $E$ and rows in $F$,

$$
                 r(E\boxtimes F)=r(E)r(F).
$$

This uses a disjointness of binary coordinates, even though the same list of sample indices occurs on both sides. It requires no probabilistic independence between lists of samples.

**Replication.** Put all source blocks and their target copies into one finite $U$. Sources are pairwise disjoint and all targets are pairwise disjoint. A source and a target may overlap. Use type-preserving identifications of each source with its copy, with an allowed change of chart on that copy. Extend each identification by a type-preserving bijection on complementary wires and, if desired, an allowed change of chart within the complement. These maps induce invertible linear transfers of the sampled spaces by transport of functions, sending the source coordinate block and its complement to their respective targets. This follows from the block assertion in both directions.

In each column replace the contribution of block $j$ by the sum of its $q_j$ copies divided by $\sqrt{q_j}$. For every occurrence on the block use the same transfer to each copy. Sums on disjoint blocks are direct sums of chains, since local chart changes can be run in parallel. The binary [replication identity](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REPLICATION.md) applies on $D_U$. It preserves the rank of every fixed matrix term in the columns. In particular the transport has not been chosen separately to fit individual columns.

**Padding.** Restriction of stars from $U$ to $S$ is onto with constant fiber size $q=L_U/L_S$ by the independent choices in the definition of a star. In $D_U(S)$ group the samples into $q$ copies of the entire list on $S$, using a single enumeration of each fiber for every occurrence in the test. The coefficients computed above repeat in these copies, with times scaled by $1/\sqrt q$ relative to $S$. Thus padding is precisely replication in the binary construction plus unused zero axes. Every finite term has the same rank computed on $S$ or $U$. Here $q$ is fixed for a given comparison of supports. No uniform convergence as $q$ grows is used.

Any finite collection of overlapping occurrences can now be evaluated on the union of its supports. Further enlargement changes no term rank. All these checks used raw occurrences, including those with different histories.

## 5. A single arithmetic space with visible and hidden tests

Here is an explicit way to put the register of §1 and the cuts of §3 in the same rational space.

Take an increasing exhaustion by finite supports $U_n$. Fix **one** countable binary realization with the replication theorem of §3. For each $n$ embed the input basis of $D_{U_n}$ in its coordinate sequence, padding by zero, and write $W_n$ for a copy of that same rational ambient space. This common choice is essential to compare ranks across stages. Use the linear action on sampled functions by inverse pullback, which takes the sample over $t$ to that over $g t$. This is a permutation of the blocks followed by linear isomorphisms. The [regular realization of the binary group](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REPLICATION.md) implements it by rational operators $S_{g,n}$. Use identity until the support of $g$ fits. Our word convention reads outputs on inputs, so the chart of $w$ is the transport of the basic output chart by $g_w^{-1}$. Equivalently one pushes labels forward and pulls readings back.

Take the ordinary algebraic ultraproduct $W$ of the $W_n$ along a nonprincipal ultrafilter. Interpret each fixed occurrence by its sequence of cuts, arbitrary before its support fits. Finite sums, intersections, rational matrix images and inverse images are interpreted componentwise, since witnesses may be chosen componentwise. On this generated family define rank by the eventual value from §4. This rank is well-defined and faithful. Equality in the ultraproduct entails equality on an ultrafilter-large set of indices. Conversely a rank distance of zero is already exactly zero at all sufficiently large indices by padding, where the local realizations are faithful. This argument is restricted to the stated generated family. It assigns no rank to arbitrary internal subspaces. For a metric completion one can instead use the [rank realization argument](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/coherent-uniform/Selection.md#4-actual-rational-subspaces).

The $S_{g,n}$ implement a genuine group action $S_g$ on $W$ because each fixed composition fits on a common tail. Now use $W\oplus W$ as the arithmetic space. An instruction has the previously specified operator

$$
 T_a=M_a\,\mathrm{diag}(S_{g_a},S_{g_a}).
$$

The two factors commute. Give a distinguished subspace of arity $r$ the rank of its rearrangement in $W^{2r}$ divided by two, whenever that rearrangement is a term in the preceding family. Lift each cut $F$ to $F\oplus F$. Rational matrix constructions in these cuts split into two copies of the original construction, so their normalized ranks are unchanged. This also applies to the equations defining the row and column box. An invertible $2\times2$ scalar matrix preserves every doubled cut. Transport by $T_w$ therefore implements the Boolean action on cuts. Every allowed word preserving a label preserves all its cuts.

Yet the diagonal $J=\{(v,v):v\in W\}$ is a legitimate auxiliary test. Its image by $T_w$ is $\{(X_w v,Y_w v):v\in W\}$ for the integer pair computed in §1. Distinct words give lines meeting only at zero because the two coefficient vectors are rationally independent. Each image has rank $1/2$, so any two distinct images have symmetric rank distance one. Even the empty word and a doubled Boolean involution are distinguishable.

Only now identify occurrences with equal observable labels. All the preceding rank identities survive because corresponding cuts actually agree. The probe $J$ is kept outside the family of independent observations. It is not counted as an observable on every block, and generation of the larger arithmetic lattice by the observable cuts is not asserted.

**What this tests about memory.** The register proves that retaining every word is compatible with the laws just derived. Removing it leaves exactly the same observable ranks. This particular register is therefore dispensable for existence. In any proposed full construction with equivariant cuts, a word with identity endpoint fixes every observable cut, hence every rational term in those cuts. Additional arithmetic information can help in constructing a representation, but a discrepancy that already changes a required observable rank cannot be excused by an invisible history.

### What if a full seed is supplied?

There is a converse for the register under an explicit hypothesis. Suppose a faithful rational realization of the observable rank structure has already been given, with the Boolean group $G$ acting on distinguished subspaces by rank-preserving automorphisms commuting with rational matrix operations. Even if that action is given only on the distinguished lattices, form the direct sum of copies of its ambient space indexed by $g\in G$. Represent a subspace $A$ by the direct sum of the copies of $g^{-1} A$ in component $g$, with rank $r(A)$. This is faithful by the identity component. Finite linear systems split component by component with finite-support witnesses. Left translation of components implements the group action by actual rational operators. Double this space and insert the integer matrices as above. The result remembers all words and preserves the supplied laws on observations.

Together with the return-trip test, this shows why a freely added register does not settle independent existence. On the observable family it can be removed, and on a given represented model it can always be added. Neither direction requires a rank on every ambient subspace.

## 6. What breaks under a change of control coordinates

Take one data bit $y$ and compare its positive unit flag with the one read after $y\gets y+f(x)$. In the sample at $b$ their columns are

$$
 (1,0,\ldots,0),\qquad (1,f(b+e_1)+f(b),\ldots,f(b+e_k)+f(b)).
$$

The columns coincide precisely when $f$ is constant on the control star. Otherwise they are distinct nonzero binary vectors and can be used together in a basis. The covariance is therefore the fraction of flat stars. Indeed in a simultaneous adapted basis each coincident column contributes $1/L_U$ and each distinct pair contributes zero. This computes an observable pair law without assuming that every family of incomparable flags has a joint classical distribution.

For two controls, mark only $00$ and let $f$ be its indicator. Exactly one center out of four is flat. Adding an unused third control gives the marked pair $\{000,001\}$. The flat centers are $110,111$. The invertible binary control transformation that toggles the two high bits when the low bit is one sends this pair to $\{000,111\}$. Every star now meets the marked pair. No star is flat.

| Marked values in a three-control cube | Covariance | Intersection rank at both medians |
|---|---:|---:|
| $000,001$ | $1/4$ | $1/4+\arcsin(1/4)/(2\pi)$ |
| $000,111$ | $0$ | $1/4$ |

The last column follows by measuring the joint positive wedge for two standard Gaussian projections. The control change leaves $y$ fixed. A symmetry would have to preserve the intersection rank in that column. It cannot act on this observable system, even if its arithmetic lift is permitted to keep arbitrary additional information.

**Averaging cannot remove the discrepancy within this sampling scheme.** Allow any fixed probability distribution over centers and bases of control directions, the same distribution for all tests. For each sample on two controls the three visited points miss one of four possible singleton marks. Averaging over the marks gives $1/4$. On three controls any four distinct sample points miss exactly $\binom42=6$ of the $\binom82=28$ marked pairs. No two-point mark contains a four-point sample. Averaging over pairs gives $3/14$. Translations and invertible linear control maps are transitive on each class of marks. With that symmetry, consistency under padding would force the two averages to agree. Their difference is **$1/28$ in covariance**. Even without three-control symmetry, if all the two-control values are $1/4$, at least one three-control value falls short by at least $1/28$.

This calculation extends to $k\ge2$ controls. Mark the zero fiber of a uniformly chosen surjective affine map from $\mathbb F_2^k$ to $\mathbb F_2^2$. Every codimension-two affine flat is counted equally by choosing the two quotient coordinates. On any affine basis of $k+1$ points the assigned colors determine the map. Surjectivity means at least three different colors occur, since any three distinct points in the four-point plane span it. A flat probe must avoid color zero and use all three remaining colors. Inclusion-exclusion and the count of independent linear rows give average covariance

$$
 c_k=\frac{3^{k+1}-3\cdot 2^{k+1}+3}
            {4(2^k-1)(2^k-2)}.
$$

Thus $c_2=1/4$, $c_3=3/14$ and $c_k\to0$. The obstruction concerns this flatness rule and fixed mixtures of such affine-basis samples. A different geometry need not obey it.

**Open problem.** The three-bit gate is available here in either of two fixed divisions of the wires. The two divisions supply different systems. To use the [two-median reduction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/coherent-uniform/Construction.md) one needs a single compatible system of all translates, including changes of roles and arbitrary finite permutations. The restricted construction above cannot simply be extended while preserving its pair ranks. A new construction must change what happens when two different observed labels are compared, while preserving exact equality for two presentations of the same label. The [externally supplied existence input](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/coherent-uniform/Consistency.md) remains separate.

## 7. A sharp test using rare flips

Take $m\ge1$, $q=2^m$, $k=q-1$ control bits and one data bit $y$.

**Theorem for this construction.** There are $q$ jointly independent positive unit readings, one for $y$ and one for each of $k$ controlled flips of $y$. Each modified output disagrees with $y$ on exactly $1/q$ of inputs. This is the minimum possible disagreement for such a flip to be independent of $y$ here. All $q$ negative unit readings are the same flag.

**Proof.** Index the controls by the nonzero vectors $v$ in $\mathbb F_2^m$. Form the parity check

$$
 H(x)=\sum_{v\ne0} x_v v .
$$

For each nonzero color $c$ use the output $y_c=y+\mathbf1_{H(x)=c}$. The baseline is $y$, with no flip for color zero. The map $H$ is onto since its columns include a basis. Its fibers have equal size. In the star centered at $x$ the colors are $H(x)$ and $H(x)+v$ for every nonzero $v$. Each color occurs exactly once.

On any star subtract the baseline column from the $k$ shifted columns. The differences are indicators of the $k$ nonzero colors on the control star, modulo constants. A combination constant on the star is zero at color zero, hence all its coefficients vanish. These columns are independent, and the baseline still has data coefficient one. Thus the $q$ original columns are a basis on **every** star. This argument does not depend on the data values at the satellites.

Use that basis in each summand of §3, grouping the axes by output. The $q$ positive readings have disjoint coordinate supports in one frame. This proves their joint standard Gaussian product law and the binary matrix independence law on these positive flags. Every negative unit label retains all controls and forgets $y$, irrespective of the flip. By the partition lemma all its cuts agree.

For sharpness take any $k\ge1$ and any marked set $M$ producing zero covariance with $y$. By §6 every control star must be nonconstant, so each meets $M$. Each mark belongs to $k+1$ stars. Counting incidences gives

$$
              2^k\le(k+1)|M|.
$$

Equality requires exactly one mark per star and forces $k+1$ to divide $2^k$. Conversely the parity check attains equality whenever $k+1$ is a power of two. Thus the lower bound is attained at every possible length. [Lean](lean/TetraStereo/Combinatorics/HistoryRare.lean) gives the covering inequality and equality for the syndrome construction at $k=2^m-1$.

**The size of the failure.** Compare with a flip applied whenever the first $m$ controls are all zero. The same fraction $1/q$ of inputs changes. Its star is constant precisely when at least two of these controls are one. Its covariance with $y$ is

$$
                   1-\frac{m+1}{2^m}.
$$

Both marked sets are affine flats of codimension $m$. Take the $m$ rows of $H$ as the first $m$ transformed coordinates, complete to a basis and translate by $c$. Such a symmetry would identify covariance zero with a number tending to one. With a coordinate flat marked at the same nonzero color $c$, even the translation is unnecessary.

| Controls | Disagreement with the original bit | Independent positive readings | Covariance for one syndrome | Covariance for a coordinate flat |
|---:|---:|---:|---:|---:|
| 3 | 1/4 | 4 | 0 | 1/4 |
| 7 | 1/8 | 8 | 0 | 1/2 |
| 15 | 1/16 | 16 | 0 | 11/16 |
| 1,023 | 1/1,024 | 1,024 | 0 | 1,013/1,024 |

The last row is a theorem specialization. The [finite enumeration](check_rare.py) stops at 15 controls. This behavior is incompatible with the project's [continuity bound for a full signed table](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/bit-stability/README.md). Here the two positive median cuts keep intersection rank $1/4$ even as their Boolean disagreement goes to zero.

**Why a shared negative is possible.** In a single classical probability space the negative of a variable determines the variable. Here the flags lie in a lattice of vector subspaces. A subspace can have many distinct complements. For the positive medians $A_i$ and their common negative median $N$, each $A_i$ is complementary to $N$ by its own signed law. The independent positive frame gives rank $1-2^{-q}$ for their sum. Modularity then gives

$$
 r\left(\left(\sum_i A_i\right)\cap N\right)=\tfrac12-2^{-q},
 \qquad \sum_i (A_i\cap N)=0.
$$

There is no simultaneous classical joint law for this entire signed family. The failure of distributivity approaches half the ambient rank while the individual Boolean changes approach zero.

**Implication for a history-based construction.** One can forget the route to the same label. One must also respect how close different labels are under rare changes. In the present model one hit anywhere in the sampled neighborhood fully separates two columns. Appending a faithful register leaves that behavior untouched.

## 8. Verification boundaries and replay

| Artifact | Checked claim |
|---|---|
| [HistoryLoops](lean/TetraStereo/Combinatorics/HistoryLoops.lean) | With injective cut transports and return paths, fixing the starting cuts on loops is equivalent to an assignment by destination on each orbit |
| [HistoryStar](lean/TetraStereo/Combinatorics/HistoryStar.lean) | Intrinsic description of the functions on a sample, including common constants |
| [HistoryWords](lean/TetraStereo/Combinatorics/HistoryWords.lean) | A word preserves the required fiber structure. Equal selected-output partitions give identical sampled function sets |
| [HistoryRecord](lean/TetraStereo/Combinatorics/HistoryRecord.lean) | The integer register is injective on lists. Distinct lists can have identical sampled spaces when their partitions agree |
| [HistoryCollision](lean/TetraStereo/Combinatorics/HistoryCollision.lean) | Counts of flat centers, linear involution, pair count and arithmetic of the deficit given the mass identity |
| [HistoryRare](lean/TetraStereo/Combinatorics/HistoryRare.lean) | The syndrome translates by the flipped index. Each star sees each color once, the fibers are equipotent, the derivative has no nontrivial relation on functions vanishing at zero and the incidence bound is sharp for these lengths |
| [Rare-flip replay](check_rare.py) and [output](rare.log) | Every one of 32,906 control centers for $k=1,3,7,15$, checking color counts, basis rank and coordinate covariance |
| [Finite replay](check_stars.py) and [output](stars.log) | 128 charts in the 2+1 sector and 1,152 in the 1+2 sector, counted separately, 11,264 sample transports, 90,112 intrinsic span and rank checks, 3,104 padding checks and one expected failure outside the group |

The chart script enumerates Boolean actions separately by sector. The Lean register theorem quantifies over execution lists. The Gaussian transfer, infinitely many supports, operator realization, independence, replication and the general averaging proof are written arguments. No claim of historical priority is made.

Check integrity and repeat the finite calculation with Python 3.10 or later.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_stars.py | diff -u stars.log -
python3 -B check_rare.py | diff -u rare.log -
~~~

The [replay script](lean/replay.sh) uses a [prepared Stereolib checkout](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544) with the matching bounded build helper, Lean 4.28.0, cached Mathlib, cgroup v2 and user systemd scopes. Read that checkout's build instructions and inspect the plans first. The run uses a fresh isolated directory and serial targets. Only the six named modules and their listed dependencies are requested.

~~~sh
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

The [logs and plans](evidence/) record the focused checks. The run verifies a 4 GiB aggregate memory ceiling, zero swap allowance, kernel replay of each named module and the printed axiom lists.

