# Why the independence is exact for every matrix test

We use the [two-scale construction](DIGITS.md) and [rational realization](REALIZATION.md). The target is the box-product equality of [Definition 5.2, (A2)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=13) on the three-bit linear supports. A construction uses any finite number of sums, intersections, rational matrix images and inverse images on cuts in its own block. For $S\le W^a,T\le W^b$, the subspace $S\boxtimes T$ consists of arrays whose columns lie in $S$ and whose rows lie in $T$.

## 1. Split the outsider before doing the matrix operations

Fix a plane of readings and a complementary singleton. We may take the first two coordinates and the third. For an arbitrary complementary split use a basis adapted to it. Replacing the lifts of any fixed finite collection of labels by the ones adapted to this basis changes each cut by vanishing rank. Inside the two-dimensional factor use consistent lifts of each plane reading, with vector components only on that factor and negative covectors annihilating the outsider. For chains use an adapted basis **within** the corresponding block and append coordinates of weight zero. The estimate of [§4](DIGITS.md#4-labels-and-arbitrary-weights) permits these choices separately for every chain. In particular neither a common splitting of incompatible plane cuts nor a common change of basis for all of them is needed.

In one summand at a finite stage the exterior tensor module is
$$
 E=A\otimes_R B,\qquad
 A=(\textstyle\bigwedge R^2)^{\otimes m},\quad
 B=(\textstyle\bigwedge R)^{\otimes m}.
$$
The exterior factorization orders the plane before the outsider. Every chosen plane cut equals a submodule of $A$ tensored with $B$. The outsider has its one monomial basis and its signed score in that basis. Each of its cuts is a direct sum of copies of $A$ indexed by some monomials of $B$.

The same argument works in all 168 relabelled summands used for the action. The same outsider patterns occur with equal multiplicities in each summand. These multiplicities are just counts of sign strings satisfying a fixed list of scalar threshold tests.

## 2. Compute the ranks

Let $K_j$ be the limiting outsider bins for the finitely many thresholds used, indexed by the membership pattern $j$. The stage versions are the spans of the corresponding outsider basis positions with the entire plane attached. They form a finite direct decomposition, with limiting masses $p_j$ given by the one-dimensional Gaussian probabilities. Keep any zero-mass bin as the zero element of the lattice.

In the adapted finite model any plane expression of arity $a$ is the direct sum of **the same** submodule of $A^a$ in each outsider basis position within a given summand. This holds by induction since the four operations act coordinatewise on a direct sum. For a rational matrix take an integer numerator as in the realization proof. The submodule on $A^a$ can have torsion and may differ between summands. Counting identical copies, then summing over the relabellings and taking the rank limit, gives
$$
                    \dim(S\cap K_j^a)=p_j\dim S.
$$
Also $S$ is the direct sum of the displayed intersections, by the same stage splitting. Changing back from all adapted lifts costs zero in the limit for the fixed expression.

On $K_j$ every outsider input is either full or zero. **Now work over the realized rational space.** On this bin the outsider expression is $K_j\otimes_\mathbb Q D_j$, where $D_j\le\mathbb Q^b$ results from the same scalar operations on the full and zero inputs. This follows by splitting the finitely many bins and applying exactness of tensoring over a field. Preimages on the ambient space split bin by bin as well. An invertible coefficient change within each bin puts $D_j$ in coordinate position, leaving the condition on columns unchanged. With $h_j=\dim_\mathbb Q D_j$, rank-nullity and additivity give
$$
 \dim T=\sum_j p_j h_j,\qquad
 \dim(S\boxtimes T)=\sum_j h_j\dim(S\cap K_j^a)
                =\dim S\,\dim T .
$$
Only rational coefficient changes on the individual summands enter this computation. Ranks add over the bins since all the summands are distinguished and disjoint.

Two nonempty disjoint blocks in three coordinates always include a singleton. Enlarge the other to a complementary plane if needed. Empty support uses only coefficient spaces. Rank continuity extends the calculation to limits of the constructions. Thus the equality holds for **all finite arities**, signed chains and thresholds. No claim about multiplicativity for arbitrary torsion modules over the finite rings is required.
