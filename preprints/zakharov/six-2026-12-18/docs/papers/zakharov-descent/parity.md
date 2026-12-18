# A parity test on all comparisons at once

[Descent](README.md) · [Two shapes](singleton.md#a-version-compatible-with-the-doubled-triangle) · [Other covers](covers.md)

Here positions and coefficients refer to the rational projection. There is **no localization assumption**. A projected comparison uses at least two distinct sites. It consists of a strictly positive probability vector on those sites and a signed integral vector $z$ of sum one with the same projected mean. Extend $z$ by zero at unused sites.

## A finite linear obstruction for singleton and full sites

Suppose each site carries one or four labels. Write $F$ for the full sites and $S$ for the singletons. Assume $F$ is hollow. This is automatic for an admissible algebraic lift with two free coordinates. Indeed a comparison among full sites alone gives a nonconstant projected zero sum of length $p$ at every large prime, using $(p-1)x+z$ occurrences at suitable split primes with $(p-1)x$ integral for rational positive weights $x$. The [planar sum theorem](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/plane/README.md#two-directions-with-arbitrary-shapes) lifts this zero sum, contrary to [reduction](replacement.md#reduction-and-the-two-label-case).

Let $W$ be the binary span of all signed vectors $z$ of projected comparisons. Then the following are equivalent.

1. Every vector of $W$ supported entirely on $S$ has even weight.
2. There is a binary vector $\beta$ equal to one on $S$, with $\beta\cdot z=0$ for every projected comparison.
3. A rational hollow lift exists with the following assignments. Give each singleton height $(1,0)$. At each full site choose one of
$$
A_0=\{(0,0),(2,0),(0,1),(1,1)\},\qquad
A_1=\{(1,0),(0,1),(1,1),(0,2)\}.
$$

**Proof.** The first equivalence is the consistency criterion for the linear equations in the full-site bits. Only a combination cancelling those columns and having odd total on $S$ can obstruct them.

For the second equivalence, both sets are hollow. The first has two binary layers with two labels apiece. The second is a parallelogram. On a mixed comparison at least one singleton participates. Hence for the mean height $(x,y)$ one has $x>0$, $y\ge0$ and $x+y<2$. Its only possible integral value is $(1,0)$. All participating heights must then have $y=0$. At each site their first entries are congruent modulo two to the assigned bit. Thus the signed sum cannot reach one when condition 2 holds.

Conversely if some projected comparison has odd signed pairing, use the sole bottom point at each bit-one site and both bottom points at every bit-zero site. Divide the positive weights equally between the two bottom points when both are used. The positive height mean is $(1,0)$. Start the signed distribution at one chosen bottom point per site. Its abscissa is odd. If a bit-zero site occurs, transferring an arbitrary integer between its endpoints changes this by any even number, so the signed mean can be made $(1,0)$. If all bits are one it already equals that point. This proves the equivalence. $\square$


For a finite test, clear projection denominators. For each subset of at least two sites and each integral point of its bounding box test for strict positive barycentric feasibility and an integral signed solution. When both exist, insert one signed solution and a basis of the integer kernel of the augmented columns (including the constant row) into $W$ modulo two. This generates precisely the required span, since the differences of all signed solutions at the same mean give the entire kernel. No bound on the signed coefficients or saturation assumption on the original ambient lattice is needed.

A simple sufficient certificate is an integer affine reading which is odd on $S$ and even at every projected comparison mean. Use its parity as the bit. As an example take all twelve directed roots $e_i-e_j$ for $1\le i\ne j\le4$. Give the six roots of the path $12,23,34$ in both orientations four labels each, and give one label to each of the other six. As in [the graph example](covers.md#an-unoccupied-mean-with-many-interacting-comparisons), the only possible mixed mean is zero. The full path sites alone are hollow by the alternating vertex parity of the path. The cut $12\mid34$ gives the required reading by summing coordinates one and two. The result constructs thirty labels in dimension five. There are many overlapping supports through zero, which is absent from the projection.

## Direct implication for arbitrary multiplicities

The same test suffices with arbitrary populations between one and four whenever every mixed comparison involves a singleton. On all other sites take subsets of the assigned shapes. The necessity statement for the prescribed shapes concerns the one-or-four case.


More generally put a fixed subset of the six integral points of $2\Delta$ at each site, of the required size and itself hollow. For each side of $2\Delta$, form the sites meeting the side and mark a bit at each for the parity of the abscissa along that side, in coordinates $0,1,2$. At a site with both parities available leave the bit undefined. The following tests suffice.

* At each of the three vertices, the set of sites carrying it is hollow.
* For each side, every projected comparison on its incident sites avoids all undefined sites and has even signed pairing with that side's bits.

Indeed the only remaining possible integral heights are the edge midpoints. A comparison at one of these uses only that side, where the parity is forbidden. These are sufficient tests, with no claim of necessity in this generality.

## Scope

In a localized singleton simplex with full center $q$, the signed totals on the corners are $k b_v$ and the center total is $1-km$. The bit equations require $\beta_q=0$ and $\sum_{v\text{ full corner}} b_v\beta_v=1\bmod2$ by using $k=0,1$. Thus this global test extends exactly those equations to unrestricted comparison geometry for these shapes. It cannot always succeed. The [odd triangle of simplices](global.md#a-parity-obstruction-with-three-parallelogram-centers) has a rational lift and inconsistent bit equations.
