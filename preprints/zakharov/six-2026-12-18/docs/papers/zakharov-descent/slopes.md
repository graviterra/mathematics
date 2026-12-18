# Solving the surviving equations by varying the directions

[Pairing](pairing.md) · [Replacing readings](exchange.md) · [One exceptional reading in the triangle](triangle3.md#one-exceptional-reading-on-three-aligned-triangles)

Consider an arbitrary rational projection $P$ with constant row and two free coordinates. The following tests allow multiple-site means anywhere, repeated sites, arbitrary projected dependencies and arbitrarily many supports. They do require structure in the **equations left after eliminating the private labels**. They can be used with new readings.

## Exact equations on the directions

Use the maximal active supports $J_i$ including single-site ones. Choose rational rows $b_i$ on them. For each support $I\subseteq J_i$ still active on $(P,b_i)$ choose a rational row $g_{iI}$ such that $(P,b_i,g_{iI})|_I$ is rational hollow. In the original admissible array its last gain gives such a choice if $b_i$ is a primary reading with nonzero height coefficient. Indeed the rational rows there then span the entire restricted evaluation space. With new $b_i$ the local hollow tests are requirements. At a surviving circuit one can take any row not killing its generator.

Write
$$
 D_{iI}=\ker_{\mathbb Q}((P,b_i)|_I),\qquad
 Z_i=\sum_I (D_{iI}\cap\ker g_{iI}),\qquad
 N_i=Z_i\cap\mathbb Q^{S_i},
$$
extending by zero and writing $S_i$ for the labels of $J_i$ shared with other supports. Choose $d_{iI}\in D_{iI}$ with $g_{iI}d_{iI}\ne0$.

First seek heights $x,y$ with
$$
 x+t_i y=b_i\quad\text{on }J_i,\qquad
 yZ_i=0,\qquad y d_{iI}\ne0. \tag{1}
$$
All slopes $t_i$ must be distinct. This is a normalization assumption. Rational affine corrections and nonzero rational scales may be included in the initial choices of $b_i$. Over the rationals, (1) gives a hollow lift. Any comparison agreeing on the heights survives the primary test on its support and then fails since $y$ there recovers a nonzero multiple of the last row modulo $(P,b_i)$.

At a shared label the points $(t_i,b_i(a))$ of all incident supports must be collinear. This gives linear equations
$$
 (b_j(a)-b_i(a))(t_k-t_i)=(b_k(a)-b_i(a))(t_j-t_i). \tag{2}
$$
The common values need not agree. For each $a\in S_i$ choose any other incident index $j_i(a)$. Set
$$
 w_{ij}(d)=\sum_{\substack{a\in S_i\\j_i(a)=j}}d_a(b_j(a)-b_i(a)).
$$
The only further closed equations on the slopes are
$$
 \sum_{j\ne i}\frac{w_{ij}(d)}{t_j-t_i}=0 \qquad (d\in N_i). \tag{3}
$$
In fact the height $y(a)$ on a shared label is the divided difference in (3), and (2) makes the choice of neighbor immaterial. Put $x(a)=b_i(a)-t_i y(a)$. On $J_i$ the prescribed shared entries of $y$ extend to a row killing $Z_i$ exactly when they kill $N_i$, by linear extension. Gaussian elimination with a fixed rational matrix recovers all private entries with free parameters. Recover $x$ by (1). This proves exactness, including cancellations of equations through private labels. The remaining conditions $yd_{iI}\ne0$ are open and are imposed after reconstruction.

## Two terms, or one common index

For each $i$ take a basis of the image of $N_i$ under $d\mapsto (w_{ij}(d))_{j\ne i}$. Discard the zero space. An equation with just one nonzero term is impossible. With two it becomes
$$
 w_{ij}(t_k-t_i)+w_{ik}(t_j-t_i)=0. \tag{4}
$$
Whether vectors with at most two nonzero entries span the image is a rational linear test, by intersecting with every coordinate pair and taking the sum. If they do, the entire closed system is linear. Thus algebraic solvability implies rational solvability, by specializing a rational basis of its solution space and the free private parameters away from the finitely many zero sets.

There is a different linearization for arbitrarily long equations. Suppose an index $o$ can be chosen so each equation (3) either has center $i=o$ or has just two terms with $o$ as one neighbor. Require each needed triple (2) to contain $o$ as well. Translate slopes to make $t_o=0$ and put $p_i=1/t_i$ elsewhere. Now (3) at $o$ is linear in $p$. Equations (2) and (4) on triples containing $o$ become linear on multiplying by the two nonzero $p$ variables. Distinctness and nonvanishing are open conditions as before. This argument can succeed even when the individual fractions are nonzero.


## Combining the two linearizations

Group equations (2) and (3) into blocks indexed by nodes of a tree. Write the indices of the slopes used in a block on its node, adding unused indices as needed. Require the nodes containing any given index to form a connected subtree. On each edge of the tree allow at most two indices common to its ends. Each block can independently use either of the two preceding linearizations with its own chosen central index if needed.

**Theorem.** Under these conditions any algebraic solution of (1) has a rational replacement. The incidence graph of the original supports need not be a tree.

All closed equations are invariant under $t\mapsto a t+b$ with $a\ne0$. Parametrize each block independently by the indicated rational functions. In a block using reciprocals one may restore a free translation. Start from the root. When attaching a child, only the at most two indices in its intersection with its parent are already assigned, by connectedness. With two shared indices apply the unique affine transformation matching the ordered pair. With one, use a translation. With none use the identity. Each operation is rational in the parameters and defined at parameters giving the original local solutions. At these parameters every transformation is the identity. Thus the resulting parametrization contains the given global witness and every required open condition survives a simultaneous rational specialization. This includes differences of slopes in unrelated blocks. Reconstruct the heights as above. $\square$

For example a surviving equation with three terms at one support need not obstruct descent even with a quadratic direction. One can attach any number of two-term systems to it along pairs of indices. Mere connectedness of all the equations provides no obstruction of this kind.

## A version with no normalization of the primary covectors

Use the same rational data $b_i,g_{iI}$ as above. Suppose now we have an algebraic witness for the following broader prescription. On $J_i$ a nonzero height covector recovers $b_i$ modulo projected rows, the directions are pairwise distinct, and the two heights kill $Z_i$ but do not jointly kill any $d_{iI}$. Allow arbitrary algebraic coefficients in the projected adjustments. This includes the original admissible array with distinct primary directions and its original surviving gains.

**Theorem.** Suppose some $J_o$ contains every label occurring in at least three supports. For $i\ne o$ require
$$
 N_i\subseteq \mathbb Q^{J_o}.
$$
There is no restriction on $N_o$. Then there is a rational hollow lift. The criterion works directly on any fixed choice of lists, including those that contain every remaining comparison after deletions.

Choose height coordinates so $x=b_o$ on $J_o$, using a global affine adjustment and a basis change. Distinctness lets us divide the other equations by the coefficient of $y$ to obtain
$$
 p_i x+y=q_i b_i+f_i P=:h_i,\qquad q_i\ne0.
$$
Here $p_i,q_i$ and all entries of $f_i$ are variables. Keep the $p_i$ distinct. At each shared label of $J_o$ put
$$
 x(a)=b_o(a),\qquad y(a)=h_i(a)-p_i b_o(a)
$$
using any other incident support. Enforce agreement among them. These equations are linear. Elsewhere a shared label has just two incident supports $i,j$, so use $x=(h_i-h_j)/(p_i-p_j)$ and $y=h_i-p_i x$.

On $J_o$ impose $yN_o=0$. On every other $J_i$ impose $xN_i=0$. **All these equations are linear** by the support hypothesis. The private extension argument supplies $y$ on $J_o$ killing $Z_o$ and $x$ on the other supports killing their respective $Z_i$. The primary equations ensure the other height on each support kills the same kernel. Finally require $yd_{oI}\ne0$ and $xd_{iI}\ne0$ for $i\ne o$. These hold at the transformed witness by independence from the primary covector on each support. Specialization gives rational heights recovering all required rows. $\square$

This also gives an exact test for the broader prescription under the stated incidence conditions, without an initial witness. Solve the linear equations. After parametrizing and clearing denominators check that the product of the required nonzero quantities is not identically zero. There is no general argument here forcing either the tree of blocks or the single distinguished support to exist.
