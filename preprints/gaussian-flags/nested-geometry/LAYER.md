# An exact boundary at six readings

Take the seven nonzero binary linear forms on three bits. A binary line has the three points $p,q,p+q$. A frame is a binary basis. Assign each reading a decreasing flag on the same rational space. Its cut is spanned by scores at least the threshold, including all ties. A common adapted basis for two flags defines their sum $\boxplus$ by adding scores. Its cuts are sums of intersections indexed by score pairs above the threshold. Thus it is intrinsic. Measure scores by normalized dimension.

## The first nonconstant layer

**Finite theorem.** Suppose every frame splits in a common basis with product law for the three scores, and for every line the three sums of two distinct flags are identical as flags. Then all seven scores are constant and equal. This holds over any field of characteristic different from two. No symmetry, Gaussian law or common marginal assumption is required.

Equality of sums for pairs sharing a point implies equality of the other two score distributions. The laws of the sums are convolutions by frame independence. Finite probability laws on the reals cancel under convolution. The lowest nonzero term of the signed difference, added to the lowest term of the common factor, cannot disappear. Every pair is on a line, so write the common law as $\mu$.

For any frame take the three-score total in its common splitting. Replacing a basis vector by its binary sum with another leaves the total unchanged. Add the pair first, use the line identity, then add the third flag. Both groupings are valid in the respective frame splittings. Permutations and these replacements generate every basis change by elimination. Hence there is a single flag $T$.

For a nonconstant law let $m$ and $m+h$ be the two lowest scores, $h>0$. Take the **same subquotient** for every frame,
$$
 W=T^{\ge 3m+h}/T^{>3m+h}.
$$
Let $U_p$ be the image in $W$ of the point cut at $m+h$ intersected with the numerator. In any frame exactly one coordinate moves up one step on this layer. The corresponding three $U_p$ therefore form an internal direct sum equal to $W$. Each has positive mass $\mu(m+h)\mu(m)^2$ relative to the original space.

Take $p,q$ on a line and complete them by an outside point. The cut of their pair sum at $2m+h$ induces $U_p+U_q$ on the layer by the same frame calculation. This subspace is identical for all three pairs on the line. Every outside subspace therefore misses the span of the whole line.

Name the basis $x,y,z$ and the other points $d=x+y,e=x+z,f=y+z,g=x+y+z$. Capital letters denote the corresponding subspaces on $W$. Each $v\in G$ has decompositions
$$
 v=d'+z'=e'+y'=f'+x'
$$
in the indicated spaces. Since $D\subset X+Y$, $E\subset X+Z$ and $F\subset Y+Z$, uniqueness in $X\oplus Y\oplus Z$ gives $v=x'+y'+z'$. Hence $2v=d'+e'+f'$. But $g$ is outside the binary line $d,e,f$. Its subspace misses $D+E+F$, forcing $v=0$. This contradicts positive mass. The [Lean proof](lean/TetraStereo/Combinatorics/NestedLayer.lean) of this implication needs even fewer incidences. The characteristic obstruction is the classical Fano argument. The step here is locating its subspaces inside the score filtration.

### A quantitative test

For common nonconstant marginals in dimension $n$ let $\gamma>0$ be the minimum spacing between distinct values in the support of $\mu*\mu$. Some two pair sums on a line differ as flags. Their joint splitting has at least one direction with scores differing by at least $\gamma$. Their squared distance is at least $\gamma^2/n$. Among three sums on that line at least two comparisons are nonzero. Thus the total of all 21 squared distances is at least $2\gamma^2/n$.

The contradiction also works for finite score laws with distinguished subspaces of strictly positive rank when nonzero, given the same frame splittings and product ranks. For genuine Gaussian laws there is no lowest score. Finer approximations can lose the numerical bound as spacing and individual rank shrink. [The exterior estimate](WEIGHTED.md) handles that problem for a specified class of lifts.

## A matching construction with any one point deleted

Delete $111$ after changing coordinates. Identify the six readings with edges of the complete graph on $0,1,2,3$. The edge $0i$ is bit $i$, and $ij$ is the sum of bits $i,j$. Replace each edge $ij$ over $\mathbb Q$ by $e_i-e_j$ in the three-dimensional zero-sum space $V$ of $\mathbb Q^4$.

For every edge set its rank is four minus its number of connected components, counting isolated vertices, in both characteristics. Forest edges are independent by leaf elimination and every other edge is a signed sum along the forest path. Thus equal binary spans give equal rational spans for sets of available readings, by testing whether each extra edge raises rank. In particular every binary frame from the six gives a rational basis.

Allow every chain of reading spaces generated at each stage by subsets of the six. Record the time of loss of each direction, with larger weights on surviving directions. Include the full space and zero. Successive extension gives an adapted basis from the six. All seven planes remain available, even the three through the deleted point. The only missing nontrivial flat is that point itself.

Use the rational flag on $V$ with those real weights $a_1,a_2,a_3$, of either sign. On the eight-dimensional exterior algebra give the basis monomial with index set $J$ score
$$
  \sum_{i=1}^3 (2\mathbf 1_{i\in J}-1)a_i .
$$
A filtration-preserving substitution replaces an included direction by a combination of directions of at least its weight. The total weight of the three directions is fixed. Applying the inverse substitution too proves basis independence. Uniform monomials give independent fair signs. Two chains in a common refinement have covariance $\sum_i a_i b_i$, including repeated weights, zeros and negative times. Positive unit point scores are independent in each frame and any pair sum is the flag of its plane with both weights one, lifted to the exterior algebra. All available pairs on each line therefore agree. This proves sharpness.

### Independence and the Gaussian limit

For disjoint supports use any frame from the six partitioned into coordinate blocks. On each block allow chains generated by available readings in its span, extended with weight zero on unused coordinates. Such flags act on the corresponding exterior factor alone, since exterior algebra takes a direct sum to a tensor product. One fixed splitting serves the entire block, independent of its adapted bases. Sums, intersections, rational matrix images and preimages preserve this form by exactness over a field. For constructions of any arity on either side, the box product has product normalized dimension by choosing complements in the two factors. This is exact (A2) on the stated domain.

Take $k$ tensor copies, add scores and divide by $\sqrt k$. Every independence identity persists. For any two flags, even on different chains, take a common adapted basis of the two exterior flags in each copy. The bivariate central limit theorem for the normalized sum of independent bounded pairs gives a Gaussian pair, including singular pairs. On a shared chain the covariance is the one computed above, which after multiplying scores by $\sqrt{\log 2}$ is the entropy-quantile pairing. The zero path stays zero.

The [rank construction](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/ULTRALIMIT.md) realizes the limiting cuts as subspaces and passes the matrix identities to the limit. Affine translations act trivially on linear partitions. Vertex permutations acting on $V$ and its exterior algebra realize all linear symmetries preserving the omitted point, since the stabilizer has order $168/7=24$ and the edge action is faithful. This is a restricted binary result. Unrestricted partitions, arbitrary replication, arithmetic comparisons and all seven positive readings together are outside its scope.
