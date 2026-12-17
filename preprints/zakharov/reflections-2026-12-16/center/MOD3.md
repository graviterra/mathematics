# At most 42 points on the 81-site ternary hyperplane

**Theorem.** Let X be a unit configuration contained in
$$
 \{x\in\{-1,0,1\}^5:\ x_1+x_2+x_3+x_4+x_5\equiv 1\pmod 3\}.
$$
Then $|X|\le42$. Negating coordinates gives the same bound with any nonzero coefficients and either nonzero right side modulo three.

The proof uses only the unit condition and the lower-dimensional bounds of four labels in an affine plane and nine in an affine three-flat. A unit configuration forbids a positive rational average of two or more distinct labels equal to an integral affine combination of those same labels. In particular a selected label cannot be the average of other selected labels. To see this, give that label and the averaging list positive weights on the averaging side and use the label alone on the integral side.

The possible coordinate sums are −5, −2, 1 and 4. The two middle levels have different restrictions. The first is controlled by a directed graph on five vertices. In the second, counting how often selected points lie in three-dimensional slices gives the bound.

## At most 16 on level −2

Translate this level by the all-ones vector. A point has entries in $\{0,1,2\}$ of sum three. It is either an arc $i\to j$ representing $2e_i+e_j$ or a triple representing $e_i+e_j+e_k$ for three different indices. Let A and B count the selected arcs and triples. Suppose we can retain exactly 17 points here. Then $B=17-A$ and exactly $A-7$ of the ten possible triples are missing.

For a fixed set of three indices all the points supported there lie in an affine plane, so at most four are selected. Two arcs with a common head form a **fork**. Their midpoint is the corresponding triple, so every fork is on a missing triple. The same holds for a directed three-cycle by taking its centroid. There are at most two forks per triple. If it contains two, its four arcs must consist of a reciprocal pair $a\leftrightarrow b$ with a common source $c\to a,b$. Call this a double fork with heads a and b. The plane bound forbids any additional arc on these three indices.

Let $d_i$ be the indegrees, $n_j$ the number with indegree j, and h the number of double forks. The number of forks is
$$
 F=\sum_i\binom{d_i}{2}=A-5+e,\qquad e=n_0+n_3+3n_4.
$$
The number of triples carrying a fork is $F-h\le A-7$, so $h\ge2+e$.

For a given head of indegree d with k reciprocal neighbors, there are at most $k(d-k)$ double forks in which it is a head. The common source must be an incoming **nonreciprocal** neighbor by the four-arc bound. Counting both heads therefore gives
$$
 4+2e\le2h\le n_2+2n_3+4n_4=5+e-2n_0-n_1.
$$
Consequently $e+2n_0+n_1\le1$. There are two cases.

* **No indegree three.** Four or five vertices have indegree two and any remaining vertex has indegree one. Then $e=0$, $h=2$ and every missing triple carries a fork. The two head pairs are disjoint, say ab and cd, with fifth vertex r. If each common source is from the opposite head pair, relabel so $c\to a,b$ and $a\to c,d$. The triple abc then has at least five arcs. Hence r is a source, say $r\to a,b$. Neither a nor b can point to r. Since r has positive indegree, we may take $c\to r$. Now r cannot be the source for cd, so after exchanging a and b if needed we have $a\to c,d$. This gives the cycle $r\to a\to c\to r$. There are no reverse arcs. The reverse $a\to r$ violates the plane bound, and the incoming arcs at a and c are already specified by their two double forks. The triple rac is missing by the cycle but has no fork, a contradiction.
* **One indegree three.** All four other vertices have indegree two. Equality forces three double forks. The degree-three head i participates twice and every other head once. Its two partners a and b are therefore distinct. There must be one common nonreciprocal source c for both. The remaining heads c and d must form the third pair. Their common source would have to be one of i, a or b and point to c. All three possibilities violate the four-arc bound on iac or ibc.

Thus even 17 points are impossible.

## At most 21 on level 1

Let E, M and O count the three types, given up to permutation by
$$
 (-1,-1,1,1,1),\qquad(-1,0,0,1,1),\qquad(0,0,0,0,1).
$$
In a slice $x_i=1$ the remaining four coordinates sum to zero. The possibilities are the six sign vectors with two plus signs (type E), the twelve directed roots $e_j-e_k$ (type M), and the origin (type O). This three-flat holds at most nine points.

**A slice containing the origin holds at most eight.** Opposite pairs are forbidden, so at most six roots and three sign vectors can occur. Two selected sign vectors have a root as midpoint. Neither that root nor its negative can occur, since the latter would put the origin in the convex hull of the three. Three sign vectors exclude three different root directions. Indeed a midpoint direction specifies the two positions where the two signs agree, and for a fixed direction the two endpoints are determined up to simultaneous negation. Thus with zero, one, two or three sign vectors the respective root caps are six, six, five or three.

**A slice without type E also holds at most eight**, and at most seven if it contains the origin. Without the origin, nine directed roots would include both an opposite pair and a directed triangle. There are eight directed triangles on four vertices and deleting at most three arcs destroys at most six. The pair and the triangle each sum to zero. Concatenate them for a positive average and subtract the pair from the triangle for a signed sum of mass one. This violates the unit condition, even if the two lists share an arc.

Count each slice by its size plus one if it contains the origin of its remaining four coordinates. This count is at most nine and at most eight without type E. Summing over the five slices gives
$$
 3E+2M+2O\le45.
$$
With 22 or more points we would have $E\le1$. At least two slices would then lack type E, lowering the right side to 43 while the left side is at least 44. This proves the bound.

## The last point

There is just one site of sum −5 and there are five of sum 4. Hence the separate upper bounds total 43. To attain this number all six outer sites must be present, with $A+B=16$ and $E+M+O=21$.

Each E forms a midpoint of type B with the all-minus site, using the original coordinates before translation. These ten possible pairings match the E and B sites bijectively. Therefore
$$
 E+B\le10,\qquad E\le A-6.
$$

Consider the affine plane parametrized by
$$
 (u,u,v,u-v,1).
$$
Its seven ternary sites comprise two of type A, two of type M, one of type O and two of sum 4. Both outer sites must occur. Averaging the remaining allowance of two over all coordinate permutations gives
$$
 \frac{2A}{20}+\frac{2M}{30}+\frac{O}{5}\le2,
 \qquad 3A+2M+6O\le60.
$$
Substituting $M=21-E-O$ and $E\le A-6$ yields $A+4O\le6$. Since $B\le10$, this forces $A=6$ and $B=10$. With every triple present no two arcs may have the same head. There are only five heads, giving the final contradiction.

This is a written proof. It gives an upper bound on the specified coset and makes no claim of attainment there or of a global five-dimensional upper bound of 42.
