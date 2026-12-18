# Eliminating affine relations and readings in either order

Further tests [vary the slopes](slopes.md), [exchange the readings](exchange.md) and [recover deleted labels](doubling.md).

[Descent](README.md) · [Surviving comparisons](patches.md) · [Rigid prescribed equations](universality.md)

This sufficient condition for descent with two additional coordinates uses **arbitrary projected comparisons**, including unoccupied means, dependent shared sites, overlapping sets of centers and any site populations. No rational planes of readings at shared sites are assumed. The test operates on a subspace of a tensor product. Each elimination may remove readings or affine relations, switching sides at any step.

## A partially prescribed pairing

Let $P$ be the rational projection including constants, $Y$ the original two height rows over $K=\overline{\mathbb Q}$. Take an admissible array and all inclusion-maximal supports $J$ admitting a projected comparison, including single-site ones of size at least two. Use $D_J=\ker_{\mathbb Q}(P|_J)$ extended by zero. Every such $J$ gains a rational-valued row over the projection and has deficiency at most one.

* In deficiency zero choose two $K$-independent covectors whose evaluations on $Y|_J$ are rational rows after affine corrections in $P$. One corrected row may vanish. Let $U_J$ be their rational span. Put $Z(J)=\{d\in D_J:Yd=0\}$.
* In deficiency one choose a covector $\ell_J$ giving the extra rational row $r_J=\ell_J Y|_J+f_J P|_J$, and put $U_J=\mathbb Q\ell_J$. Take all $I\subseteq J$ still active on $(P,r_J)$, as in the [surviving comparison test](patches.md#only-the-remaining-comparisons-impose-equations). On $D_I^*=\ker_{\mathbb Q}((P,r_J)|_I)$ put $Z_I=\ker Y\cap D_I^*$. Take $Z(J)=\sum_I Z_I$.

Form rational spaces and the following subspace of their tensor product.
$$
T=\left(\sum_J D_J\right)\Big/\left(\sum_J Z(J)\right),\qquad
U=\sum_J U_J,\qquad M=\sum_J U_J\otimes \pi D_J\ \subseteq U\otimes T .
$$
Here $\pi$ is the quotient. Write $A:U\to(K^2)^*$ for inclusion and $B:T\to K^2$ for the map induced by $Y$. The functional
$$
\lambda(u\otimes t)=A(u)B(t)
$$
is **rational on $M$**. Indeed at each generating rectangle the affine corrections vanish on $D_J$, leaving the values of rational rows on rational vectors. All dependencies between rectangles are respected by the original pairing.

**Lemma.** It suffices to find rational maps $A',B'$ into the rational dual plane and plane having pairing $\lambda$ on $M$, subject to the following finite open conditions.

1. At deficiency zero, keep the two chosen images under $A'$ independent.
2. At deficiency one, keep $A'(\ell_J)\ne0$. For each surviving $I$ choose one $d_I\in D_I^*\setminus Z_I$ and require $B'(\pi d_I)\ne0$.

**Proof.** Extend $B'\pi$ to rational heights on all labels by linear extension. Equality of rows on $D_J$ means equality on $J$ modulo projected rows. Thus all chosen rational readings are recovered, which suffices on every subset of a deficiency-zero $J$. Indeed a rational basis on $J$ restricts to a spanning list for the evaluation space on every subset.

In deficiency one any remaining comparison has support among the tested $I$. On each such $I$ the original rational rows must gain another dimension over $(P,r_J)$, since otherwise the comparison on these rows contradicts admissibility. Only one extra dimension is available. A gaining rational row therefore cuts out exactly $Z_I$ on $D_I^*$, of codimension one. The new height map kills $Z_I$ and is nonzero on $d_I$, so a linear combination of its rows recovers that gain modulo $(P,r_J)$. This excludes every remaining comparison. All open conditions hold at $A,B$. $\square$

One may enlarge the quotient kernel by any rational subspace killed by $Y$. A useful alternative is $T=Y(\sum_J D_J)$ with $\pi=Y$ and $B$ the inclusion. One can also use a formal direct sum for $U$, mapping each summand by its actual covectors under $A$. The argument requires only rationality of $\lambda$ on $M$ and the specified open conditions.

## Eliminating a block

Extend scalars to $K$ when computing ranks at the original witness. Let $H\subseteq U$ be rational. Put
$$
W=\operatorname{im}\big(M\longrightarrow(U/H)\otimes T\big).
$$
One may retain just $H$ on the left if the map
$$
1\otimes B: W_K\longrightarrow (U/H)_K\otimes K^2 \tag{1}
$$
is injective. The new problem is on $H,T$ with $M'=M\cap(H\otimes T)$ and the restricted functional and witness. There is a symmetric operation retaining $L\subseteq T$ on the right, testing with $A\otimes 1$. In codimension one, (1) asks that the remaining equations on the deleted row involve at most two independent vectors and that their images be independent over $K$.

**Theorem.** If a sequence of these operations reaches $M'=0$, there is a rational hollow lift preserving the projection and all populations.

**Proof.** Choose a rational complement of $H$ in $U$. Once $A'|_H$ and $B'$ are given, the unknown entries on the complement are subject to linear equations. Choose a basis of $M$ extending a basis of $M'$. Only the equations for the additional basis vectors remain. Their coefficient vectors are precisely the images of a basis of $W$ under $1\otimes B'$. Thus (1) supplies a square pivot minor nonzero at the witness. Keeping this minor nonzero lets us solve for the pivot entries, leaving all other entries free. This gives a rational parametrization of extensions and recovers the original extension at its original free entries.

Reverse the steps, starting with free maps when there are no equations. The composite rational functions are defined at the original parameters over $K$. Clear denominators and multiply all required nonzero minors, denominators and a nonzero component of each required nonzero vector. Their product is a nonzero polynomial over $\mathbb Q$, so some rational parameter values keep it nonzero. Apply the lemma. $\square$

For example, suppose $T$ has a basis in which every $\pi D_J$ is a coordinate subspace. For each basis element take the sum of the $U_J$ at which it occurs. If each such sum has a basis whose images under $A$ are independent over $K$, one can delete all of $T$ in a single step. This allows arbitrarily many irrational directions. General eliminations do not need a common coordinate basis.

## The smallest space to retain is computable

There is no need to search the Grassmannian of rational subspaces to find the largest possible deletion on either side.

For a left deletion start at $H=0$. Compute
$$
C_H=M_K\cap\big(H_K\otimes T_K+U_K\otimes\ker B_K\big).
$$
Enlarge $H$ by the smallest rational subspace $S\subseteq U$ with $C_H\subseteq S_K\otimes T_K$. To find $S$, take a basis of $C_H$ in a number field containing all the data. Contract it with the coordinate functionals of a rational basis of $T$, expand the resulting vectors in a rational basis of the number field and take the rational span of all coefficient vectors in $U$. This works since membership in any rational subspace is tested by rational equations, hence separately on each coefficient. Repeat until $H$ stops growing.

The final $H$ satisfies (1). Indeed the displayed $C_H$ is exactly the inverse image in $M_K$ of the kernel tested in (1), and at termination lies in $H_K\otimes T_K$. Conversely every admissible retained $H_*$ contains every iterate. If $H\subseteq H_*$ then $C_H\subseteq C_{H_*}\subseteq (H_*)_K\otimes T_K$. Thus the iteration produces the unique smallest admissible retained space. It takes at most $\dim U$ strict enlargements. The right side works in the same manner.

### The final residual spaces are independent of the order

Suppose one has already restricted to $U',T'$ by other steps. If $H$ was admissible for the earlier left deletion then $H\cap U'$ is admissible in this restriction. Indeed $U'/(H\cap U')$ embeds into $U/H$, and the new projected tensor space embeds into the earlier $W$. The same injectivity therefore persists. The assertion on the right is symmetric.

It follows that any terminal pair of spaces, meaning one with no proper deletion left, lies inside every pair reachable by the two operations. Prove this by induction along any sequence from the original data. If the terminal pair lies inside the current pair, intersect the proposed deletion with it. This is an admissible deletion there, so must retain the entire terminal pair. Applying the inclusion in both orders proves uniqueness. Consequently the alternating computation decides whether **these eliminations** suffice, independently of the choices of order. The starting representation of the pairing is fixed in this assertion.

## Further linear extensions

A simultaneous deletion can also work. Choose rational $H\subseteq U$, $L\subseteq T$ such that $M$ has zero image in $(U/H)\otimes(T/L)$. Thus every tensor of $M$ belongs to $U\otimes L+H\otimes T$. Modulo $H\otimes L$ it has two canonical components in
$$
(U/H)\otimes L\quad\text{and}\quad H\otimes(T/L).
$$
On $M/(M\cap(H\otimes L))$ require joint injectivity over $K$ after applying $1\otimes B|_L$ and $A|_H\otimes1$ to the two components respectively. This suffices to retain $H,L$. The absence of the double quotient term makes the new equations linear in both sets of deleted entries together, and joint injectivity gives the required pivot minor. The earlier one-sided computation does not search these additional choices.

The method preserves particular rational rows. A nonempty residual system indicates a limitation of the chosen elimination, and even a proof of irrationality for these prescribed pairings would still allow [different rational witnesses](rigid.md). The general conjecture remains open here.

## Two checks and a minimal obstruction

The [sixteen-label example](example.md) has four maximal supports with three independent projected relations apiece, one per private center label. Those twelve relations are a basis of the global relation space, since the four shared corners are independent. After the primary test the levels are affinely independent, so the surviving kernels are zero. Each column sees just one nonzero reading. All columns can be deleted immediately, despite the irrational cross-ratio.

For the [twelve-label example](rigid.md#construction) take formal row symbols for the four primary readings. The columns are the four pair differences $w_j$ and one private relation per center. Again the surviving kernels are zero by affine independence on each level. Each private relation sees only its own reading and can be deleted. The residual $4$ by $4$ system has all twelve off-diagonal entries prescribed. No further one-sided elimination is possible. For any proper retained space on the left, some basis vector $u_i$ survives in the quotient. Its three neighbors on the right give three independent tensors in $W$ whose images under (1) span at most two dimensions. The same argument applies on the right.

**Every one of the twelve signed differences is essential to the irrationality of this matrix completion.** If one off-diagonal equation is dropped, the remaining pairings have a rational realization in the plane, including all four private equations if desired. Indeed the incidence graph on the four rows and four nonprivate columns was connected and three-regular before the deletion. Any nonempty induced subgraph after deletion has a vertex of degree at most two. Otherwise it would contain every original neighbor of each of its vertices and therefore the whole connected graph, including an endpoint of the missing edge. At either side every pair of the original four image vectors is independent, by the formulas for $L_i,w_j$ in the example. Thus deleting a degree-at-most-two vertex is a legal step, and iteration empties the system. With all twelve differences present the [elimination giving $a^2=-3$](rigid.md#necessity-from-the-eight-corner-labels) rules out even a real solution.

This last minimality statement concerns the prescribed entries only. Dropping an entry does not by itself justify the original local comparison test. A [different binary construction](rigid.md#a-rational-replacement-keeping-the-entire-base) proves actual descent for this example.

### Explicit certificates for all twelve deletions

Use the off-diagonal signs in the matrix $L_i(w_j)$ in the [construction](rigid.md#construction). For a deleted position $(i,j)$, multiply just its sign by **$-5$**. Fill the diagonal with three times the following tuple, where $+$ and $-$ mean $1$ and $-1$. The row is $i$ and the column is $j$.

| $i$ | 1 | 2 | 3 | 4 |
|---:|---|---|---|---|
| 1 | — | $(+,+,0,-)$ | $(+,-,-,0)$ | $(+,0,+,+)$ |
| 2 | $(+,+,+,0)$ | — | $(0,+,-,-)$ | $(0,-,-,-)$ |
| 3 | $(+,0,-,-)$ | $(0,-,+,+)$ | — | $(0,-,-,+)$ |
| 4 | $(+,-,0,+)$ | $(0,+,+,+)$ | $(0,+,+,-)$ | — |

Each resulting integer matrix has rank two. To verify, expand the sixteen minors of order three obtained by omitting one row and one column. All vanish. The principal minor on the two indices outside the deleted pair has determinant $1$ or $-1$, since one of those diagonal entries is zero and the off-diagonal entries are signs. In particular a rational rank factorization gives the desired two-dimensional realization. For instance deleting position $(1,2)$ gives
$$
\begin{pmatrix}
3&-5&1&1\\
-1&3&-1&1\\
1&-1&0&1\\
-1&-1&1&-3
\end{pmatrix}.
$$
The first two rows are respectively four times row three plus row four, and minus twice row three minus row four.
