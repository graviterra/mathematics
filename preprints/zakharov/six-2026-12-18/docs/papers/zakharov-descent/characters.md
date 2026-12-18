# Fractional heights from the group of signed comparisons

[Descent](README.md) · [Hollow covers](covers.md) · [Parity](parity.md)

Here is a way of avoiding any choice of centers. It works with arbitrary rational projections and includes comparisons at unoccupied means. The input has one or more labels at each of a finite set $V$ of projected sites. A mixed test means a projected comparison involving two or more distinct sites.

Retain the **integer** signed vectors, rather than reducing them modulo two. Form
$$
G=\mathbb Z^V/\langle z:\ z\text{ is the signed vector of a mixed test}\rangle_{\mathbb Z},
\qquad g_v=[e_v]\in G .
$$
Compute generators of the relation lattice by the [same finite procedure](parity.md) before reduction modulo two. A character here is a homomorphism $G\to\mathbb Q/\mathbb Z$. Represent values in $[0,1)$. For every mixed test, the signed combination of these representatives is an integer. This is the key constraint. Positive averages are unconstrained modulo one.

## A dimension-independent sufficient condition

Choose $e$ characters. Call a site detected if one of them is nonzero on $g_v$. Suppose the undetected sites form a hollow set. At every site where exactly $j$ characters vanish, one may simultaneously put up to $2^j$ labels, with $e$ additional rational coordinates.

**Proof.** In a coordinate with nonzero character value use that value on every label of this site. In a coordinate of zero character value allow both zero and one. Use distinct vertices of this product. Single-site tests are excluded by the binary coordinates. A mixed test must use a detected site. In a detecting coordinate the positive average is strictly between zero and one, whereas the signed height is integral. $\square$

For instance, with two additional coordinates, suppose every site outside some hollow collection $F$ carries at most two labels and each site of $F$ carries at most four. If the signed total on the complement of $F$ is always divisible by a fixed $g\ge2$, use a character equal to $1/g$ off $F$ and zero on $F$, and one zero character. This works also if every such signed total is zero.

## Three labels with two coordinates

Suppose $F$ is hollow, with at most four labels per site. Allow three labels at every site outside it. Suppose two characters $\chi,\psi$ vanish on $F$ and satisfy
$$
0<\chi(g_v),\quad 0<\psi(g_v),\quad
\chi(g_v)+\psi(g_v)<1\qquad (v\notin F).
$$
Then a rational hollow lift exists with the prescribed populations and two additional coordinates.

At $F$ use subsets of the unit square. Elsewhere use subsets of the triangle with vertices $(0,0),(1,0),(0,1)$ translated by $(\chi(g_v),\psi(g_v))$. All heights lie in $2\Delta$, and every translated point is strictly interior. Every mixed test uses a translated point, so its positive height mean is interior as well. Its signed height is integral by the two characters. The interior contains no integral point. This proves the assertion.

In particular a common divisor $g\ge3$ of the signed totals outside $F$ suffices here by using the same $1/g$ twice. If an algebraic lift exists, one may always take the full sites as the hollow collection by [the planar argument](parity.md).

## A single site below full

Suppose $x$ is the only site with fewer than four labels. Assume an admissible algebraic lift by two additional coordinates. If $x$ has at least three labels, rational descent is automatic, **even without the character condition**. Every mixed test contains $x$ by hollowness of the full sites. Use two independent height differences there as a basis of the height plane, so these differences become the two coordinate vectors. Every local rational reading on any support containing all labels at $x$ now has rational height coefficients by evaluation on those two vectors. In particular every maximal mixed active support has rational coefficient space. Maximal active supports can always include all labels at each of their sites by splitting positive weights and extending signed coefficients by zero. A support confined to a single site outside the mixed tests can instead be realized separately by a square. Every active restriction has deficiency at most one, so [terminal specialization](triangle.md#rational-specialization-and-supports) finishes the argument.

The same reasoning applies when any site of population at least three meets all mixed tests, regardless of the other populations. For an exceptional site of size one or two, the character criterion suffices if the gcd of its signed coefficients in mixed tests is different from one. We use gcd zero when all those coefficients are zero. Thus a failure with only one site below full would require a singleton or pair whose possible signed coefficients generate the whole integer group.
