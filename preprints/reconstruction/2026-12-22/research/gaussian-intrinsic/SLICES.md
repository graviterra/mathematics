# Coordinate-line tests for a possible irrational coefficient

**Graviterra · Gaussian flags and reconstruction · Written proof**

Use the [three-variable transfer reduction](TRANSFERS.md) and the [Wronskian calculation on a line](WRONSKIAN.md). An irrational scalar witness in the Gaussian diagram would have to exploit several variables simultaneously. There is a finite-dimensional obstruction for each of the three coordinate directions, even when the other two variables occur in the same factors. It applies to arbitrary finite constructions, including those that cut an image into its spatial pieces.

## 1. The setup

Write $R_N=\mathbb Z/2^N$ and $U_L$ for polynomials in $x,y,z$ with individual exponents in $[0,L)$, over the indicated coefficient ring. Basic input columns are
$$
                         f(x,y,z)^L U_L .
$$
Here $f$ is a product from the transfer list, including monomial translates. Work in a large enough rectangular box of monomials. Each spatial node is also such an input. Coordinatewise rational operations on tuples and auxiliary witnesses have the usual meaning, and normalized length is ordinary binary length divided by $NL^3$. One node has rank one. Restrict the two output variables of a construction $P$ to a single node, using rational intersection with the two copies of that node. Every witness in the transfer criterion can be taken in this form.

Use dyadic $L=2^{\lceil\log_2 N^2\rceil}$ rather than $2^N$. For completeness, identify eight copies of a box with the doubled box by separating the parity classes of exponents. A repeated input becomes $f(t^2)^L U_{2L}$ where $t=(x,y,z)$ and squaring is componentwise. Both this input and $f(t)^{2L}U_{2L}$ lie in
$$
                   f(t)^{2L-2N} U_{2L+C_fN} .
$$
Indeed $f(t^2)=f(t)^2+2H(t)$, and only the terms with fewer than $N$ errors survive in its $L$th power. One can enlarge the containing polynomial box for this estimate. Multiplication by a polynomial nonzero modulo two gives a split injection on every finite box into a sufficiently large box, by the domain property modulo two. Thus both subspaces have equal length and their containing space exceeds that length by $O_f(N^2L^2)$ for $L\ge N$. The normalized error is $O_f(N/L)$. A primitive scalar line on the output node is unchanged under the repetitions. Nonexpansion for the four operations and dyadic summation transport every fixed limiting test and every test with a fixed scalar to the stated sizes.

For a chosen direction, say $x$, keep $x$ variable and specialize $y,z$ to constants in an unramified extension of the arithmetic coefficient ring. Each primitive input becomes the one-variable space
$$
                       f(x,y,z)^L R_N[x]_{<L}
$$
with coefficients in the extension. Use the full $x$-degree interval of the ambient box as the new whole space, and retain all rational equations defining $P$. The scalar node is also taken to its specialized image. Denote the limiting one-variable rank by $r_x(P)$, normalized by $NL$ and by the residue-field degree.

All irreducible nonconstant factors of the transfer list are at most linear in each individual variable. For a generic specialization, factors depending only on the other variables specialize to units, leading coefficients in $x$ stay units, and distinct roots in $x$ remain distinct modulo two. Here “generic” means avoiding a **fixed finite list of nonzero polynomial equations** modulo two. For precision, first factor the list modulo two and identify equal factors. Products may be lifted as products of the chosen factor lifts, since changing the lift of a polynomial by a multiple of two has vanishing normalized effect on the columns by the same expansion as above. Two nonproportional linear factors over $\mathbb F_2(y,z)$ have a nonzero resultant, so exclude its zero set. The analogous rules hold in the other two directions.

The specialized column is described by the orders at its roots and a degree bound. Its ambient and node intervals therefore give the filtered polynomial systems of the one-variable theorem. All integer weight data are independent of the chosen generic specialization. Although the residues and the unramified extension can vary with $L$, the error bounds in that theorem remain uniform. The coefficient equations and the local flags on their coefficient spaces are constant, with coefficients in $\mathbb Q_2$. One may use the same maximal-degree subspace and induced flags over $\mathbb Q_2$ throughout. To justify this last assertion and uniformity we give details below.

## 2. Uniformity for moving unramified extensions

One can avoid a variable coefficient field entirely by using one complete discretely valued extension $K$ with valuation group $\mathbb Z$, uniformizer $2$ and residue field $\overline{\mathbb F}_2$. For example complete the union of the finite unramified extensions. All computations of lengths of finite free matrix systems over a finite unramified ring agree with the elementary-divisor lengths after passing to this ring and normalizing by the residue degree. In fact one may choose all evaluation points for any fixed $N,L$ in one finite unramified extension.

Here is the necessary uniform version of the one-variable argument. The possible maximum of the degree expression
$$
                 d(W)=-\sum_a s_a(W)
$$
is unchanged on extending the field from $\mathbb Q_2$ to any characteristic-zero field extension, where all the coefficient flags are defined over $\mathbb Q_2$. Indeed the sums $s_a(W)$ are weighted sums of dimensions of projections, adding a multiple of $\dim W$ if some weights are negative. Hence $d$ is supermodular on subspaces. There is a unique largest maximizing subspace. Passing first to an algebraic closure, this maximizer descends by Galois invariance, using its row-reduced echelon matrix. Nonvanishing and vanishing of minors specify each possible pattern of projection dimensions. Any such pattern realizable over a further extension is realizable over the algebraic closure, by the weak Nullstellensatz. This proves the assertion.

In the Wronskian proof, after choosing the Smith gap one needs coordinate restrictions attaining each $s_a(W)$ with determinant valuations bounded on the chosen primitive rank-$r$ coefficient planes. Compactness of the integral matrix group is unavailable over the infinite residue field, but the following replacement works. If the desired bound failed, take the purported sequence of examples and a free ultrafilter. For their integral valuation rings take the ultraproduct and quotient by the ideal of elements whose valuations tend to infinity along it. This is a domain because the sum of two bounded nonnegative integer valuations is bounded. Take the fraction field. It has characteristic zero and contains $\mathbb Q_2$ since all fixed nonzero integers retain finite valuation. A primitive Plücker coordinate of the chosen planes is a unit along the ultrafilter after fixing the coordinate index. The limiting Plücker data thus specify an $r$-plane over this field. Every fixed coordinate restriction basis attaining its weight sum has nonzero determinant there, so its determinant valuation is bounded along the ultrafilter. Only finitely many places and coordinate bases are involved. The universal nonpositive degree test applies over this extended field by the preceding paragraph. The Wronskian contradiction is now unchanged. All other bounds in the one-variable proof use only unit differences of point coordinates, fixed coefficient data and elementary-divisor calculations. In particular they are uniform in our good specializations.

It follows that for each fixed term (also with a fixed extra $2$-adic scalar) the normalized one-variable rank converges uniformly at these points. Its limit is an **integer** since all orders and degree slopes are integers. For a rational term supported on one binary node its rank is thus zero, one or two. If $c\in\mathbb Q_2\setminus\mathbb Q$, then
$$
                          2r_x(P\cap G_c)\le r_x(P).
 \tag{1}
$$
To see this rigorously even though the specialized columns need not themselves be rational, use the one-variable rank formula. The coefficient kernels and lists of local flags, hence the ranks in that formula, depend only on the multiplicity data of the points and the constant coefficient matrices. Realize the same finite list of distinct points by **ordinary rational numbers** in characteristic zero. The ordinary part of the one-variable theorem applies there, without reduction modulo two. Then $P$ is a rational subspace, whereas $G_c$ is an irrational line on each coefficient. Project the parameter subspace of $P\cap G_c$ onto ordinary polynomial coordinates of full parameter rank. Every rational linear functional vanishing on its projected graph vanishes identically, as $c$ is irrational. This gives the inequality in each ordinary degree, then (1) on passing to the limit.

## 3. The slicing inequality

For every term restricted at output to a single node, including a term with a fixed primitive scalar pair, write $r(P)$ for its three-variable rank. We claim
$$
                      r(P)\le r_x(P).
 \tag{2}
$$
Choose $L^2$ pairs of good residual values of $y,z$ for which evaluation on the box of polynomials with each exponent below $L$ is invertible modulo two. This can be done successively. A polynomial not identically zero does not vanish on every point of the good Zariski open subset over the infinite algebraic closure of $\mathbb F_2$. Therefore the good point evaluations span the dual of the box. Lift the chosen points in one finite unramified extension. The determinant of the evaluation matrix is a unit.

On a single spatial node, evaluation at these $L^2$ points is injective: the monomial translate of the node is nonzero at all chosen points in the other variables and multiplication by the corresponding power of $x$ is injective. The same argument works on any fixed list of tuple coordinates separately restricted to prescribed inputs $f_i^LU_L$, since each specialized $f_i$ is nonzero modulo two and hence a non-zero-divisor. All primitive memberships pass to the specialized memberships and rational equations pass to the same equations. Thus any output tuple, with its witnesses, maps into the direct sum of the $L^2$ specialized output spaces. Extension of the coefficient ring preserves the original system of submodules by freeness. The length bound follows by summing the $L^2$ specialized lengths, dividing by $NL^3$ with the residue degree normalization, and applying uniform convergence.

A related form concerns a fixed system of rational equations on variables each independently constrained to one primitive column. The three-variable normalized rank of any coordinate projection of its solutions is bounded by the corresponding one-variable normalized rank. On the one-variable side these coordinate ranks are an ordinary matroid rank function, since each coordinate has capacity one and the normalized limiting ranks are integral. The same conclusion holds separately for each axis.

**Consequence.** For a witness to a nonrational scalar in the strict transfer criterion
$$
                     2r(P\cap G_c)>r(P),
$$
all three specialized ranks must equal two. Indeed $r(P\cap G_c)>0$ forces each one-variable intersection rank positive by (2). This rank is an integer, so by (1) the rank of the binary output must be two. Every generic coordinate specialization of the putative witness has therefore lost its scalar constraint entirely.

This necessity does not by itself give a converse to (2). For instance the node at the origin and a node shifted by exactly $L$ in the $y$ direction have zero intersection in the three-variable system, yet on specializing $y,z$ to units they become the same node in the $x$ direction. More generally the individual projections can discard constraints coupling the variables.
