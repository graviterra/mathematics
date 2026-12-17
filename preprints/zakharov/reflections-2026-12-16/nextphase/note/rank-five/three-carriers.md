# Localization for three marked faces down to 110 vertices

This written lemma uses the same two preprints and notation as the [124 exclusion](obstruction-rank4.md). It removes the equality problem at 123 for **three** carriers. At 123 the simultaneous section can also involve a fourth carrier. The [four-face proof](four-carriers.md) treats this case.

Let $X$ be a five-dimensional unit configuration of $N\ge110$ points in its generated affine lattice. Take at most three maximal marked faces $F_i$. Adjoin finitely many nonvertex lattice sites $Q$ all of whose carriers belong to that list. Write $T=X\cup Q$, $U_i=X\cap F_i$, $n_i=|U_i|$ and $a_i=n_i-\dim F_i-1$.

**Claim.** Any quartic evaluation relation on $T$ is supported on $Q\cup\bigcup_i U_i$.

## Retain the two halves of the degree budget

Use reduction at sufficiently large primes as in [Wu and Peng, Lemma 4.1](https://doi.org/10.5281/zenodo.25068162). For a relation $h$, let $B$ be the two-free contraction of the zero-sum indicator against $p-2$ copies of $h$, and $c$ its one-free contraction. Write $E$ for the functions on $T$ that are affine on each $T\cap F_i$. The proof of that lemma gives

$$
\dim E\ge N-\sum_i a_i,\qquad B(hf)=cf\quad(f\in E),\qquad h(x)^{p-1}=c\quad(x\in X\setminus\bigcup_i U_i).
$$

On intersections of faces the local affine functions agree since the common vertices span the intersection. Nonconstant zero sums on $T$ occur within one of the selected faces, giving the middle identity by summing the function values along the tuple. We may avoid finitely many primes to preserve all fixed rational ranks used below.

Suppose $c\ne0$. The polynomial $B(u,v)$ has total degree at most five. Terms of degree at most two in $u$ contribute columns from $P_2$, the space of quadratic evaluations on $T$. Every remaining term has degree at most two in $v$, and there are at most 21 such $v$-monomials. As $E\subseteq\operatorname{im} B$ we obtain

$$
\dim E\le21+\dim(E\cap P_2)\le42.
$$

The key is that the intersection must come from quadratics that are affine **on each selected face**.

## Counting the missing quadratics

By [Peng and Wu](https://doi.org/10.5281/zenodo.25066650), $a_i\le27$, and for faces of dimension at most three $a_i\le5$. Thus some $a_i\ge23$, since their sum is at least 68. This face is a facet with $n_i\ge28$.

On any facet with $n_i\ge28$ the cubic evaluations are independent by the following two-free contraction. A nonzero cubic dependence has full support by the one-free contraction. Its two-free contraction is then diagonal and nonsingular, of total degree at most four. Terms of degree at most two in the first slot and the remaining terms of degree at most one in the second give rank at most $15+5=20$. This contradicts $n_i\ge28$. Here one uses the intrinsic lattice of the facet configuration for reduction, which is valid by restriction and affine invariance.

There are 35 cubic monomials through degree three in four variables. A nonzero quadratic vanishing on $U_i$ accounts for five independent vanishing cubics, by multiplying by affine forms. Two independent quadratics account for at least nine. To see the latter, homogenize to degree two in five variables. The spaces of their linear multiples intersect in dimension at most one by unique factorization. Consequently for $n_i\ge28$ the dimension of the space of vanishing quadratics is at most one, and for $n_i\ge31$ it is zero.

The homogeneous quadratic part in five variables of any function in $E\cap P_2$ must therefore restrict on the tangent four-space of the large facet to a space of dimension at most one. Indeed subtract the affine function on that facet. Restriction to its tangent hyperplane has kernel the five multiples of its normal linear form by a linear form. Including the six affine coefficients gives $\dim(E\cap P_2)\le6+5+1=12$. Hence $\dim E\le33$.

Now $\sum a_i\ge77$, forcing three facets with every $a_i\ge23$. Two of their tangent hyperplanes are distinct, since a convex polytope has at most two facets in any given parallel class. The common kernel of the two homogeneous restrictions is one-dimensional, spanned by the product of their two normals. Thus $\dim(E\cap P_2)\le6+1+2=9$ and $\dim E\le30$. It follows that $\sum a_i\ge80$, so each $a_i\ge26$ and all three $n_i\ge31$. Both quadratic defects now vanish, yielding

$$
\dim E\le21+6+1=28<110-3\cdot27\le\dim E .
$$

This contradiction forces $c=0$ and proves the claim. Only a localization statement follows. In particular this does not rule out 110-point configurations.
