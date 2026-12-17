# From finite tensor flags to a linear structure

This note gives the step from normalized dimensions to actual subspaces, including the midpoint test against **every** filtration. It applies over any fixed field to the finite flag models in [the replication argument](REPLICATION.md). It is a written proof. The target definitions are [Ulam, §§2, 4 and 5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4).

## 1. Realization of the rank limit

Choose a free ultrafilter on the positive integers and write \(\lim_*\) for its limit. At stage \(n\) take a nonzero finite-dimensional \(K\)-space \(E_n\) of dimension \(d_n\). Use the following vector space over \(K\)
\[
 W=\left(\prod_n\operatorname{End}_K(E_n)\right)
 /\left\{f:\lim_*\operatorname{rank}(f_n)/d_n=0\right\}.
\]
For a finite index set \(I\), a member of \(W^I\) is then represented by maps \(f_n:E_n\to E_n^I\), modulo the same normalized rank criterion. This follows by bounding the rank of a column of maps between the largest and the sum of its coordinate ranks. Given \(U_n\subseteq E_n^I\) linear, put
\[
 \widehat U=\{[f]:\operatorname{im} f_n\subseteq U_n
                    \text{ for some representative at all }n\},\quad
 r(U,V)=\lim_*\frac{\dim U_n-\dim(U_n\cap V_n)}{d_n}.
\]
The quantifier means that a single representative works throughout the sequence. Equivalently the maps followed by projection onto \(E_n^I/U_n\) have normalized rank tending to zero along the ultrafilter. Indeed, choose linear complements of \(U_n\) and subtract the complementary parts.

Then \(\widehat U\subseteq\widehat V\) exactly when \(r(U,V)=0\). Sufficiency follows from the quotient criterion. For necessity map \(E_n\) onto a subspace complementary to \(U_n\cap V_n\) in \(U_n\), or onto a \(d_n\)-dimensional subspace of that complement if the complement is larger. The resulting quotient ranks divided by \(d_n\) tend to \(\min(1,r(U,V))\). This explains the use of endomorphisms in place of sequences of individual vectors.

Take as distinguished all \(\widehat U\). Sums and scalar-matrix images commute with the hat operation by choosing linear lifts at every stage. For intersections start with a representative mapping into \(U_n\). Its rank modulo \(U_n\cap V_n\) is its rank modulo \(V_n\). For preimages under a matrix \(t\), the rank modulo \(t^{-1}V_n\) is the rank after applying \(t\) modulo \(V_n\). The quotient criterion therefore gives exact intersections and preimages too.

The distance \(\delta(U,V)=r(U,V)+r(V,U)\) is the ultralimit of the normalized symmetric rank distances. The triangle inequality holds already for the directed discrepancies by bounding the loss from \(U\) to \(U\cap V\cap Z\) in two steps. In particular \(r\) is well-defined on hats. Properties (D1)–(D4) now follow from finite-dimensional linear algebra. In checking chain identities one can replace representatives by nested ones using successive intersections, with zero change in the limit. The mass is one.

For completeness, extract from a Cauchy sequence a subsequence \(U^m\) with successive distances below \(2^{-m}\). Let \(B_j\) be the set of stages \(n\ge j\) at which all the first \(j\) successive distances satisfy the corresponding strict bounds. These nested sets belong to the ultrafilter. At stage \(n\) take the representative of \(U^j\) at the greatest \(j\) with \(n\in B_j\), or of \(U^1\) if there is none. On \(B_m\) its distance from \(U^m_n\) is at most \(2^{1-m}\). This gives a limit for the original sequence. A monotone chain is Cauchy because its distance between two members is the absolute difference of their bounded dimensions. The limit satisfies (D5) by closedness of inclusion.

One may restrict the distinguished subspaces in every arity to the metric closure of those constructed from any specified family of steps together with zero. The four linear operations are continuous. For a fixed second argument, each of sum and intersection contracts the directed discrepancy, as do image and preimage under a fixed matrix, by the quotient dimension bound. Thus this restriction still satisfies (D1)–(D5) and gives the density in (A3) relative to the chosen steps. Any stagewise linear symmetries preserving the steps in the limit and satisfying the group laws eventually on each fixed finite list act by isometries on the restricted structure.

## 2. Gaussian steps

Use the tensor scores of [§1 of the replication note](REPLICATION.md), with vanishing largest weight. For each fixed finite set of tested supports assume the same finite flag recipes apply at all sufficiently large stages, allowing extra inactive tensor factors. Keep the hats of all threshold spaces. Each pair of finite flags splits in a common basis, by choosing complements on their intersection grid. The two scores in that basis are weighted sums of independent centered, bounded pairs with fixed finite distributions for each active block. Their covariance matrix is the sum of the block covariance matrices because the weights have squared norm one. The central limit theorem applied to linear combinations gives the centered Gaussian pair with this covariance, even for singular covariance. Each coordinate of positive variance has a continuous limiting distribution. Each coordinate of zero variance is identically zero at every relevant stage and the weak inequality at threshold zero must be retained.

Hence the rank of every pair of steps and of its intersection is exactly the corresponding Gaussian tail or joint tail. The hats are decreasing and left-continuous as lattice filtrations since the marginal tails are left-continuous and dimension is strictly increasing and continuous on monotone sequences. The same argument at infinity gives the required top and bottom limits. The two integrability conditions follow from the second moments. This proves (O3), and (O2) wherever the finite recipe realizes the specified entropy pairing. Scaling and relabellings implemented by the recipes pass through directly.

For disjoint supports, suppose the constituent spaces and flag steps decompose as active tensor factors times the entire unused factors. This property persists under every finite construction, since tensoring with a vector space preserves sums, intersections, images and preimages. For two disjoint blocks write the full space as \(A\otimes B\otimes C\). A constructible subspace for the first has the form \(S\otimes B\otimes C\), with \(S\subseteq A^I\), and for the second the form \(A\otimes T\otimes C\), with \(T\subseteq B^J\). The row and column constraints defining the box product intersect in \(S\otimes T\otimes C\), by taking complements of \(S,T\). Normalized dimensions multiply, including after passing to hats. This is (A2) on the given supports. Finally the rank of every finite column sum is the limit of its stagewise ranks by Section 1. The replication estimate thus gives (O7) for every replication datum with the indicated factor identifications.

## 3. The midpoint inequality

Suppose a proposed sum is implemented by adding the two stagewise scores in a common splitting. We prove that the hats of its steps implement the sum in Definition 2.6, even though an arbitrary test filtration need not split in that basis.

First work in one finite space \(E\) of dimension \(D\). Let \(Y,Z\) be the two flags and \(M\) the flag with the averaged weights in a common basis. For a subspace \(U\), let \(D_Y(U)\) be the sum of the jumps of the induced flag \(U\cap Y^a\), counted with multiplicity. It equals the **minimum** weight sum over all nonzero maximal minors of a basis matrix of \(U\) in these coordinates, where the selected rows contribute their \(Y\)-weights. Indeed, scan the coordinate functionals on \(U\) from lowest to highest weight and keep each independent new row. For every cutoff \(a\) this takes exactly \(\dim U-\dim(U\cap Y^a)\) rows below \(a\), the maximum possible for an independent selection. Therefore
\[
  2D_M(U)\ge D_Y(U)+D_Z(U),
\]
with equality for the whole space.

Take an arbitrary finite test flag \(P\) with distinct weights \(p_1<\cdots<p_s\). In a splitting of \(P,Y\) the normalized pairing is
\[
D\langle P,Y\rangle=p_1D_Y(E)+
  \sum_{j=2}^s(p_j-p_{j-1})D_Y(P^{p_j}).
\]
Using the minimum inequality term by term gives \(2\langle P,M\rangle\ge\langle P,Y\rangle+\langle P,Z\rangle\). Since \(Y,Z,M\) split together, the usual quadratic identity for their squared norms holds. Expanding the distances proves
\[
 d(P,M)^2\le\tfrac12d(P,Y)^2+\tfrac12d(P,Z)^2-\tfrac14d(Y,Z)^2 .
\]

To pass to the limit first take a finite test flag of hats. Represent it at all stages with the same finite weight list and nested steps by successive intersections, using the whole space and zero at the extremes. The four distances in this inequality converge along the ultrafilter to the distances of the limit flags. Here are the details. Each pair law is specified by the masses of its upper rectangles by [Ulam, Proposition 2.9](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=6), and these converge by the intersection formula of Section 1. Thus integrals of bounded rectangular step functions converge. The second-moment tails are uniformly negligible since the test weights are bounded and the tensor scores have uniformly bounded fourth moments by expansion using independence, centering and the squared norm of the weights. Approximating the squared difference on bounded rectangles now gives convergence of its integral.

For a general test filtration \(P\) round its weights down to a grid of mesh \(1/k\) and clip to \([-k,k]\), obtaining a finite flag \(P_k\). Its steps are steps of \(P\), top or bottom. In the pair law of \(P\) and any one fixed comparison flag, rounding and clipping the first variable gives exactly the pair law for \(P_k\) and that flag, by inspection of upper rectangles. The first variables converge in mean square by dominated convergence. Thus each distance converges, proving the midpoint inequality against every test filtration, without assuming a common splitting of three flags or the triangle inequality for their distances.

The same proof applies to the averaged weights when the proposed sum is degenerate. It proves (O5) and the addition part of (O6) whenever implemented by the finite recipe. The distance part of (O6) follows when lifting both flags adds the same score in a simultaneous splitting of those two flags and the lift direction, since the score difference is unchanged.

These arguments reduce the restricted object to the finite flag identities. They do not extend the admissible index family, construct local lattices, or prove (A4)–(A6).
