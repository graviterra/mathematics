# Seven questions and the geometry of shared information

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local findings, 19–20 December 2026.** The earlier notes below are written mathematical deductions. Independent agents reviewed arguments and checked finite comparisons. The [formal coverage guide](../gaussian-formal/README.md) identifies which results now have Lean proofs and where hypotheses remain. No novelty or priority claim is made.

## The span and the union

[New paper](../pdf/residue-window.pdf) · [LaTeX](../pdf/residue-window.tex) · [Lean proofs](../gaussian-formal/TetraStereo/Gaussian/Witness.lean) · [Four papers, proofs and replay evidence](../gaussian-formalization.zip)

Take the two coins and their parity. At the median, the span rank minus the intersection rank is at most $2/3$. Every event model matching the six single and pair masses gives $3/4$. At threshold two the span alone is already too small for a probability union with those pair data. The first result measures the failure of distributivity. The second rules out preserving even seven numbers in a common event model.

With arbitrarily many readings the discrepancy between the rank of the span and any pair-compatible union probability approaches one. This is a restriction on the probability interpretation in [Question 4](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=55). It leaves open which other information a tensor functional in higher dimensions could carry.

For an arithmetic object the span rank can be read at any chosen prime after combining scaled rays and observing only the first residue layer. The preparation uses arbitrarily large scales. The new note also proves an exact identity between finite-precision kernel excess and image loss.

## What can be recovered at one prime

[The geometry at one prime](../pdf/one-prime.pdf) · [LaTeX](../pdf/one-prime.tex) · [All three papers and sources](../pdf/gaussian-reconstruction.zip)

Fix any arithmetic object. At a single prime, the labeled lattice points of all scaled paths determine the global ranks of every finite construction. A single path has its exact Gaussian position relative to the base lattice. For a pair of paths, let
$$
r_{\ell,t}=t^{-1}\operatorname{rel}_\ell\big(\lambda_\ell(F(tx)),\lambda_\ell(F(tx'))\big).
$$
Then
$$
[x,x']=\tfrac12(\|x\|^2+\|x'\|^2)-\pi\lim_{t\log\ell\to\infty} r_{\ell,t}^2.
$$
Sections 5–8 give error estimates. The same global ranks can be recovered from the marked reductions at any unbounded sequence of primes. These results prove the numerical statement discussed on [page 42](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=42). The module realization in Question 5 remains open here.

## Selection, uniqueness and parity

[Independence by selection and the uniqueness of field objects](../pdf/independence-by-selection.pdf) · [LaTeX](../pdf/independence-by-selection.tex) · [Companion on heights](../pdf/context-and-heights.pdf)

Existence of a chain model with (O1),(O2) implies existence of a possibly different field object with (O1)–(O7), (A2) and (A3). Starting from a field object, the selection can retain every two-flag law. Section 9 gives continuum many nonisomorphic realizations in each nonempty category of [Question 2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=54) under isomorphisms of the displayed data. The arithmetic construction even keeps all reductions fixed. These distinctions use ambient structure and leave uniqueness of the generated ranks unresolved.

Sections 10–10.1 show how parity supplies the graph of an isomorphism between complementary subspaces. Iterating that experiment recovers every prime-field matrix test using only unary sums and intersections of cuts. None of these arguments supplies a sequence of finite rational spaces satisfying exact independence with vanishing seven-reading error.

## What the two coins determine

For the AND of two independent fair bits paired with the first bit, the [exact four-outcome range](pairing.md) is $[2h/3-\sqrt{h(1-2h/3)/3},h/2]$ in bits, where $h=h_2(1/4)$. The published two-bit model is the right endpoint. The proof constructs a model for every value in the interval. All of those particular assignments identify the four singleton questions, so none extends unchanged.

With arbitrary finite supports and replications we obtain
$$
\boxed{0.20243173454<k\le h/2-1/8=0.2806390622\ldots .}
$$
The exact unrestricted value and its uniqueness remain unresolved here. The parity question and either original coin have pairing zero in both settings.

## Heights, independent observations and the two coins

**There is a hole in the space of observers.** The [midpoint separation theorem](separation.md) gives, in the metric whose squared norms are measured in bits,
$$
 \inf_{x\text{ admissible}} d\!\left(F(x),M(F_{Z\land W},F_Z)\right)>0.0003 .
$$
Here $M$ is the metric midpoint and $Z,W$ are independent fair bits. Even signed paths with unboundedly many fresh coordinates cannot approach that point. The same proof gives a positive bound at every fixed interior point. More generally, a finite tree of positively weighted report sums belongs to the closure of the admissible paths exactly when it already comes from a chain of coarsenings of the finite joint report. See [the finite reduction](separation.md#4-a-general-finite-reduction).

The [full height manuscript](../pdf/context-and-heights.pdf) and its [LaTeX source](../pdf/context-and-heights.tex) give a written answer to [Question 1 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=54). Within the paper's underlying rank structure, (O1) and (O2) suffice. The first six pages derive disjoint addition, convexity in the shifts and invariance under a common external path. The earlier [two-copy proof](heights.md) used (O7). The stronger proof averages arbitrarily many copies with weights $1/n$.

The same manuscript proves a Gaussian convolution formula for all finite constructions, classifies the directions preserving height, recovers all construction ranks from height data, and gives the subgradient conditions behind Remark 7.5. The arithmetic estimate at the primes is outside the proof.

The [independence proof](independence.md) deduces the matrix independence identity (A2) when one block is arbitrary and the other is generated by a compatible family. Any two paths qualify on the second block. The unrestricted case with incompatible families on both sides is open in this argument.

Three complementary approaches gave the following results.

* [Products and channels](channel-leap.md) proves exact additivity of the pairing on heterogeneous independent products from the scalar doubling test. The strict AND deficit survives independent catalytic conversion.
* [Recovering a path](deformation-leap.md) recovers ordinary levels from a variational problem. If one full geometry can realize another's uniform-report pairings by positive weighted paths, all their indicator pairings agree. Existence of that representation is a separate hypothesis.
* [Extremal rank tables](rigidity-leap.md) characterizes Gaussian tables as extreme points after dropping (O3), for tables built from disjoint blocks of at most two paths each. The [uniqueness criterion](rigidity-leap.md#8-a-single-test-for-uniqueness) gives the squared range of the AND median intersection rank as four times a maximum covariance of two replicated median events in this weaker class. The maximum has not been evaluated.

## Numerical bounds for the unrestricted pairing

### Combining the lower bounds

Use the [data processing and resampling laws](full-pairing.md) and the parameters in [the four-outcome proof, §3](four-point.md#3-eliminate-the-other-three-pairings). There are three simultaneous inequalities on the same pairings. Adding them with the weights in that proof cancels every unknown except $k$,
$$
 C(h)+Dk=Q_1+Q_2+\lambda Q_3,\qquad \lambda>0.
$$
The [residual label construction](residual.md) gives $Q_1>0.00091268800621$. The [two-sided marking argument, §4](two-sided.md#4-a-sharper-second-inequality-for-the-four-outcome-test) gives $Q_2>0.00002288038437$. Each construction bounds an expression in the original pairings, so they may use different auxiliary experiments. Both estimates apply to every fixed unrestricted assignment. Since $Q_3\ge0$, the enclosures for $C,D$ imply
$$
 k>\frac{0.909708296696363+0.00091268800621+0.00002288038437}
 {4.498523253410910}>0.20243173454.
$$
This is a bound on all such geometries, with no claim of attainment.

### What changing the reports can achieve

The [recoding theorem](recoding.md) rules out one route to nonuniqueness. Suppose one simultaneous replacement of the ordinary reports, with a positive scale allowed for each, transforms one full system of indicator pairings into another. On each finite support this replacement must amount to a common integer number of independent copies, up to relabeling. Normalized replication then fixes every pairing. The theorem does not assert that arbitrary geometries admit such a relationship.

## Strictness of the information bound

The [four-outcome proof](strictness.md) forces a gap of at least $(5-3\log_2 3)/8$ bits for the pairing of a single fair bit with the AND of two independent fair bits. The proof uses exact changes of labels and only a special case of reordering a flag sum. A separate finite estimate already forces strictness on a cube with 2,496 coordinates. The [elliptic examples](elliptic.md) realize the pair on the four points of order dividing two and distinguish arbitrary maps from isogenies on a uniform subgroup.

A fresh adversarial reviewer checked the reordering identity, the exceptional cases of the binary matrix argument, the changes of coordinates and the arithmetic of the finite comparison. The review identified a variable-name slip and an incorrect PDF page reference, both corrected.

## What changed since the research overview

The [published bound](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/optimal-gap/TILT.md) already answers the vanishing-error question negatively in the exact signed finite rational model. At unit variance the mean of the 84 elementary positive squared costs exceeds $0.0226214$. See [TiltBound.uniform and TiltBound.defect](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/optimal-gap/lean/TetraStereo/Combinatorics/TiltBound.lean#L113-L127). Earlier necessary conditions on hypothetical vanishing sequences must be read in that light.

* [Disjoint dual frames](finite-gap.md) strengthens the worst squared cost bound to $D>0.0243026471$. A five-level example has $D=1/2$. The optimal general constant is unknown. The [common two-level problem](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/optimal-gap/README.md) already has infimum $1/2$ when the bias may vary.
* [Information and conditional questions](information.md) bounds the pairing of arbitrary positive report flags under the specified full partition laws. In particular, if the only dependence consists of a deterministic common report, the geometry gives exactly its entropy. The general upper bound uses arbitrarily many copies. The conditional coin example also has a proof on one support.

These statements have different hypotheses. The [seven-reading limit](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/seven-closure/SEVEN.md) uses finite rings en route to a rational space. The first theorem concerns finite stages that are vector spaces over the rationals or reals. The second assumes access to partitions outside the seven-reading construction. Neither settles unrestricted arithmetic existence.

## What a single tripod measures

On each Fano line, three pairs recover the same two bits. Since the pair totals are twice the metric midpoints, their squared distances are four times the squared distances of those midpoints. Each pair-total comparison occurs with four choices of an outside observer. The [spectator identity](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/arithmetic-depth/GAP.md) therefore gives

$$
\frac1{21}\sum_{\text{seven lines}}\ \sum_{\text{three midpoint pairs}} d(M_i,M_j)^2
>\frac{0.0226214}{4}.
$$

Some two proposed midpoints of a single line stay more than $0.0752$ apart. This follows from the published mean estimate. The strengthened maximum estimate uses other comparisons too.

## Audit of the finite calculation

Enumerate the nonzero masks $1,\ldots,7$ in three bits. Take all triples of distinct masks with nonzero XOR. For each pair in a triple find the unique nonzero mask orthogonal to both under the binary dot product. The three resulting masks form its dual triple. This gives 28 frames and 28 distinct dual triples.

There are 84 unordered elementary comparisons and 42 unordered comparisons between frames whose dual triples are disjoint. These sets are disjoint. The second comparison never means that six coordinates are probabilistically independent.

Exact matrix checks on these lists verified the residual expansion, the centered incidence identity, orthogonality to $Y$, both transition identities for $K_0$, and the quadratic form of $Q$ in §3 of the finite proof. The calculation uses the mean over 28 frames and the mean over seven lines. The final inequality can also be checked while keeping the two comparison averages separate. Let $E$ denote the first average and $S$ the second, both for positive totals. Use $3v\le E$ and $\langle W,LW\rangle\le S/2$ in that proof. With its constants,

$$
\begin{aligned}
a&=(l-k)/3+t(2h/9-\eta)/3,\\
b&=3t/(224\epsilon),\\
\frac{aE+bS}{a+b}&>
\frac{3325209904473683}{136825008705250914}.
\end{aligned}
$$

Indeed $a/(a+b)=1405314023840/1726672833917$. The maximum dominates this weighted average. The rational evaluation is a check on the calculation. The passage from the original flags to operators rests on the mathematical argument in the note.

## What the adversarial review tested

The fresh reviewer checked that the finite proof uses one common metric, that spectator cancellation precedes contraction, and that no single splitting of all the flags is assumed. For the information bound the reviewer checked the use of a single bin map across conditional laws, divisibility of the exact repair, the entropy losses, and the direction of the many-copy inequality. The review prompted explicit wording that the change of labels moves all reports together. The reviewer found no counterexample under the stated hypotheses. This is an internal review, separate from peer review or kernel verification.
