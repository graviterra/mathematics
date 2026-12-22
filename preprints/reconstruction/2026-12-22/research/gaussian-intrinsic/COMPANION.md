# Exact ranks at every finite arithmetic extension

**Graviterra · Gaussian flags · Written proof**

Let $D$ be the seven-reading diagram and $B\subseteq\mathbb Q_2$ its [constant coefficient field](DEPTH.md). The [scalar separation theorem](GAP.md#4-a-transcendental-arithmetic-scalar-has-exactly-the-shears-rank-law) computes the rank law in the transcendental case. Here is its finite-degree counterpart.

Let $K/B$ be any finite extension **inside** $\mathbb Q_2$, of degree $d$, and choose any $B$-basis. For any finite rational construction on old labels together with scalar graphs of $c_1,\ldots,c_j\in K$, one has
$$
 \boxed{\qquad r(P(c_1,\ldots,c_j))=
                \tfrac1d\,r(P^{[d]}(M_1,\ldots,M_j)).\qquad}      \tag{1}
$$
Here each old predicate in $P^{[d]}$ is repeated on $d$ copies, and $M_i$ is the $B$-matrix of regular multiplication by $c_i$, using consistently the transpose convention below. These matrices have old graphs. Thus the entire finite-extension rank law is the ordinary scalar-extension law over $B$, with normalization by the extension degree.

**Proof.** Write $e=(e_1,\ldots,e_d)^{\mathsf T}$ for the column of basis elements. Define $(M_c)_{ij}$ by $c e_i=\sum_j(M_c)_{ij}e_j$. Then $M_c e=c e$ and the matrices obey the ring operations. For an old subspace $Y$ write $\iota Y$ for its image under $y\mapsto (e_1y,\ldots,e_dy)$. This is an isomorphism to its image in the full arithmetic diagram, and $\iota Y\subseteq Y^d$ since arithmetic scalars preserve every old label.

For any old relation $J$ in $d$ copies of an arity $a$, the [minimizer formula](GAP.md#3-the-minimizing-relation-can-be-taken-invariant) gives
$$
                 d\,r(J\cap\iota V^a)\le r(J),                    \tag{2}
$$
where $V$ is the unary space. Indeed the corresponding finite $B$-linear inequality is elementary. If the intersection after scalar extension has dimension $s$, choose $s$ tuple coordinates projecting its underlying parameter space in $\mathbb Q_2^a$ onto $\mathbb Q_2^s$. The projection of the $B$-space on these coordinates in all copies has to be all of $B^{ds}$, since a $B$-linear functional annihilating the column $e$ in each of $s$ independent positions must vanish by independence of the $e_i$. Apply the minimizer formula to $r(J)-d\,r(J\cap\iota V^a)$.

Now take a matrix $A$ over $K$ on any old domain $Y$. Its regular substitution $\widetilde A$ on $Y^d$ has old image and kernel, and $\widetilde A\iota=\iota A$. Consequently (2) gives both
$$
                 d\,r(\ker A)\le r(\ker\widetilde A),
            \qquad d\,r(\operatorname{im} A)\le r(\operatorname{im}\widetilde A).
$$
They are equalities because the two sides sum to $d\,r(Y)$. An arbitrary term is the output projection of the kernel of a matrix on a product of old domains. Its rank is the difference of two kernel ranks, appending the output coordinates to the equations for the second kernel. This proves (1).

For a scalar $c$ algebraic over $\mathbb Q$, the rational companion substitution gives every rank correctly if and only if $[B(c):B]=[\mathbb Q(c):\mathbb Q]$. Sufficiency is (1). If the degree drops, the minimal polynomial over $B$ vanishes on $c$ but does not vanish on the rational companion matrix, whose minimal polynomial is unchanged on extending the coefficient field. The image ranks differ. Its $B$ coefficients have old graphs, and one may replace those graphs by sufficiently good finite rational approximants while retaining a strict discrepancy. Thus a discrepancy is witnessed already by finite rational constructions.

Together with generic specialization in the transcendental case, this gives a comparison to rational tests for **all** ordinary arithmetic scalars. In particular $B=\mathbb Q$ holds exactly when every algebraic scalar obeys the rational companion rule and every transcendental scalar obeys rational generic specialization.
