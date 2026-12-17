# Multiple private reflections in dimension five

Let $S$ be the occupied residues of lattice sites of a unit configuration modulo three in its generated affine lattice. Let $A$ be a carrier whose private nonvertex sites span dimension four modulo three. Let $Q$ be their residues and $T$ the residues represented by any site outside $A$. Then

$$
|T|\le105.
$$

This bound is sharp for the reflection restrictions by themselves. If there are at least six distinct private sites and $|T|=105$, then $|S|\le113$ and $6\le |Q|\le7$. If $|Q|=7$ at equality then $|S|=112$. If $|T|=104$ then $|S|\le116$.

## Reduction to three layers

Choose lattice coordinates in the generated affine lattice. The rational hyperplane of $A$ has a primitive integral normal. Its lattice has rank four and is a direct summand after translation.

**Rank condition.** The conclusions above require that the private residues affinely span dimension four modulo three. A minimum-volume private simplex in real dimension four has five distinct residues containing no ternary line. Otherwise trisection of a pair or averaging a triple gives a new private site reducing the determinant. Since every five points in a ternary plane contain a line (a cap has at most two pairs in each of the four directions), this only guarantees residue dimension at least three. The [rank loss calculation](RANKDROP.md) treats this alternative.

Assuming the rank condition, translate and change ternary coordinates to write $A$'s hyperplane as $H\times\{0\}$ with $H=\mathbf F_3^4$, and include $B=\{0,e_1,e_2,e_3,e_4\}$ in $Q$. A lattice average of three sites, one private to $A$ and one outside it, is impossible. Its minimal face would be marked, and any carrier containing it would contain both sites. Thus

$$
 S\supseteq Q\cup T,\qquad S\cap(-T-Q)=\varnothing.
$$

Write $T^0,T^+,T^-$ for the sets of first coordinates in each layer. Then $|T^+|+|T^-|\le81$ by the reflection at zero. Equality implies one side is full and the other empty, since $T^++B$ avoids $-T^-$ and therefore equals $T^+$, a set invariant under a basis.

In fact the sum is at most 77 if both sides are nonempty. The directed graph on $\mathbf F_3^d$ with steps $e_i$ stays strongly connected after deleting at most $d-1$ points. Induct from the directed triangle. Split into three layers along the last coordinate. If each loses at most $d-2$, each stays strongly connected and some directed vertical triangle stays intact. If all $d-1$ losses are on one layer, the other two complete layers communicate by such a triangle, and every surviving point in the defective layer has a vertical predecessor and successor in the complete layers. Consequently $|(T^++B)\setminus T^+|\ge4$ when both sides are nonempty, since deleting this boundary disconnects $T^+$ from $-T^-$. This proves the improvement.

## Independent sets in the middle layer

Within $H$, first remove $-Q-Q$. Two surviving points $x,y$ are adjacent if $-x-y\in Q$. The reflection restrictions imply that $T^0$ is independent in this graph. Conversely every independent set $I$ in it gives a feasible residue solution with $T^0=I$, one outside layer full and the other empty, and $S^0=H\setminus(-I-Q)$. This checks sharpness for residues only.

It suffices for the universal bound to take $Q=B$. To refine it, adjoin any sixth point. The affine coefficients of this point on $B$ sum to one, so its nonzero coefficients up to permutation are exactly the six sign lists below. All permutations of the basis are affine symmetries. Enlarging $Q$ only reduces the available independent sets.

| Q | Surviving vertices | Independence number | Number of maxima | Maximum $|S^0|$ at that size |
|---|---:|---:|---:|---:|
| basis | 66 | 24 | 750 | 33 |
| $--$ | 63 | 24 | 24 | 32 |
| $++-$ | 61 | 22 | 442 | 33 |
| $+---$ | 60 | 22 | 199 | 33 |
| $++++$ | 60 | 22 | 199 | 33 |
| $-----$ | 60 | 20 | 360 | 30 |
| $+++--$ | 60 | 20 | 36 | 30 |

[Exact checker](isoreflect.py) · [Output](isoreflect.log). Run with assertions enabled from this directory.

~~~sh
set -eo pipefail
env -u PYTHONPATH python3 -B isoreflect.py | diff - isoreflect.log
~~~

The recursion splits independent sets at a vertex by excluding it or including it and excluding its neighbors. To compute the maximum, vertices of degree zero or one can always be included by exchange. At degree two one can include the vertex or include both neighbors when nonadjacent, since a maximum containing only one neighbor permits exchange. Enumeration then uses the full two-way split and prunes only by the computed maximum. Histogram keys are $(|I|,81-|-I-Q|)$.

## Equality restrictions

If the rank condition holds and at least six private sites exist, at least six distinct residues occur. Otherwise, two private sites coincide modulo three. Divide their difference by the largest power of three possible and travel along the resulting equally spaced segment. Every lattice point in its interior is private by the face condition, so all three residues of a line occur, inconsistent with just the five basis points.

At $|T|=105$ one outside layer is full and the other empty. In particular $S$ misses the empty outside layer. A sixth private point must be of type $--$, completing a line through two basis points. For these 24 maximal $I$ the checker also tests every further possible private point. Such a point has to lie in $H\setminus((-I-Q)\cup(-I-I)\cup Q)$. In twelve cases this set is empty, and in twelve it is a singleton. Adjoining that singleton yields a seven-point set with two disjoint lines, and then $S^0=I\cup Q$. For $|T|=104$ one outside layer has at least 80 points. The opposite layer is absent from $S$ by its reflections at $B$. The checker gives $|S^0|\le35$ for every independent set of size 23 or 24.

More generally $|T|\ge102$ forces a single occupied outside layer of size $a\ge78$, with the opposite layer absent even from $S$. For any site $x$ on that occupied layer, at least $2a-81$ residues $y$ there have $-x-y$ there as well. Any representative of $y$ shares a carrier with $x$ by taking the integral mean, with the trivial exception of three copies of one old vertex. In the case of a private $x$ on a carrier $D$, every representative of each such residue lies on $D$, possibly also on other carriers.
