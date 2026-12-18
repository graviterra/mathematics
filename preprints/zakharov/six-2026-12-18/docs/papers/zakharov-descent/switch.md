# A one-entry replacement where the changed support becomes active

[Four-support theorem](fourreadings.md) · [Original sign matrix](rigid.md) · [Summary](README.md)

Here is a six-dimensional example in the branch with $\min\delta_i=2$. The original twelve readings on triple relations have no real realization. Keep eleven of them. The new twelfth entry makes the **whole changed support** active on its new primary row. A second reading borrowed from a different support gives a rational hollow lift anyway. The example has seventeen labels, far below the threshold for a failure of stabilization.

## The algebraic configuration

Use five nonnegative coordinates $x_j$ of sum four and two further heights $y$. Write
$$
 p_j=4e_j\ (1\le j\le5),\qquad q_j=2e_j+2e_5,\qquad
 c_i=\mathbf1-e_i\quad(1\le i,j\le4\text{ for }c,q).
$$
Take one label over each $p_j$ at height zero, two over each $q_j$ at heights $\pm u_j/2$, and one over each $c_i$. Write $J_i$ for all labels with $x_i=0$, for $1\le i\le4$.

Use $s^2=-3$, $t=(1-s)/2$ and
$$
 u_1=(s,-1),\quad u_2=(1,s),\quad u_3=(1,-1),\quad u_4=(1,1),
$$
$$
 \ell_1=(1,0),\quad \ell_2=(0,1),\quad \ell_3=(t,1-t),\quad \ell_4=(1-t,-t).
$$
The off-diagonal entries $\sigma_{ij}=\ell_i u_j$ are
$$
 \begin{pmatrix}
 *&1&1&1\\
 -1&*&-1&1\\
 1&-1&*&1\\
 -1&-1&1&*
 \end{pmatrix}.
$$
These twelve entries alone force a square root of $-3$ by the [pair calculation](rigid.md#necessity-from-the-eight-corner-labels). Choose the height of $c_i$ and the primary reading on $J_i$ as
$$
 y(c_i)=-\tfrac14\sum_{j\ne i,\ j\le4}\sigma_{ij}u_j+\eta_i,\qquad
 0\ne\eta_i\in\ker\ell_i,\qquad
 r_i=\ell_i y+\tfrac14\sum_{j\ne i,\ j\le4}x_j.
$$
The reading is binary, zero at $c_i,p_5$, one at each other corner in $J_i$, and splits every incident pair.

Any comparison has a nonnegative integral mean of sum four, hence some zero coordinate. The fifth facet contains just four independent corners. On $J_i$ the comparison must stay on one level. At zero the labels are $p_5$, one at each of three $q_j$, and $c_i$. The four labels other than $c_i$ are independent in projection. The affine expression of $c_i$ uses $1/2$ at each $q_j$ and $-1/2$ at $p_5$. Its lifted discrepancy is $\eta_i$, so all five labels are affinely independent. At one the sites are $p_j,q_j$ for $j\ne i$, $j\le4$. A signed mean has even fifth coordinate, forcing the positive support into either the corners or the three midpoints. Both lists are independent. This proves admissibility.

All $J_i$ are active in the projection, since the center is interior to its facet. The four $u_j$ are rationally independent and span $\mathbb Q(s)^2$ over $\mathbb Q$. Therefore no nonzero height form reads all four differences rationally. Each $J_i$ has one rational gain and deficiency one, because any two incident differences span the height plane and the three incident differences are rationally independent. The triple $T_j$ consists of $p_5,p_j$ and the pair at $q_j$. Its height image on projected relations is $\mathbb Q u_j$. Deleting the three labels of $T_j$ outside $J_j$ lowers the projected rank on the union of triples by one, so $\delta_j=2$. The old surviving kernels vanish by the two level checks.

## Eleven unchanged entries

Take rational vectors
$$
 u_1=(1,-1),\quad u_2=(-1,-1),\quad u_3=(3,1),\quad u_4=(1,3)
$$
and covectors
$$
 \ell_1=(1/4,1/4),\qquad\ell_2=(-1/2,1/2),\qquad
 \ell_3=(1,0),\qquad\ell_4=(0,1).
$$
These give precisely the same table except $\ell_1u_2=-1/2$. Both families remain pairwise independent. This is the [single-parameter construction](fourreadings.md#one-parameter) at $a=-1/2$. Retain the formulas for the heights at the corners and pairs, and use the old center formula with these new vectors and rational nonzero $\eta_i$ for $i=2,3,4$. Put $y(c_1)=(-2,-1)$.

On $J_1$ use the same formula for $r_1$ with the new $\ell_1$, denoting the result by $r_1'$. It changes the two values over $q_2$ to $1/4,3/4$ in positive and negative height order. No other primary values change. The height discrepancy of $c_1$ from the old zero-level combination is now $(-2,-1)+(u_2+u_3+u_4)/4\ne0$, so that old level remains independent. The other old level has no active subset.

The whole $J_1$ is active on $(P,r_1')$. For a positive mean on the noncenter labels use mass $1/12$ on each $q_j$ site, equally split, $5/24$ at each $p_j$ for $j=2,3,4$, and $1/8$ at $p_5$. This has projection $c_1$ and reading $3/4$. Mix it with weight $2/3$ against weight $1/3$ at $c_1$. The reading is $1/2$, also achieved by the signed combination of $c_1$ plus the negative-height label of $q_2$ minus its positive-height label.

## Borrowing the second reading

Use on $J_1$ the binary reading
$$
 b=\ell_2 y+(x_3+x_4)/4.
$$
It gives one at $c_1,p_3,p_4$ and splits the pairs over $q_3,q_4$. It is zero on $p_5,p_2$ and both labels of $q_2$.

On the upper level the second projected coordinate is one at $c_1$ and zero elsewhere, so the center cannot mix. The remaining upper labels are handled by the fifth coordinate as before. On the lower level each of $q_3,q_4$ is the only label of its site and is isolated by its own coordinate divided by two. The remaining four labels consist of $p_5,p_2$ and the pair at $q_2$. They are a nondegenerate parallelogram because their two diagonals have the same midpoint and independent directions. An affine map to the binary square proves hollowness. The three other facets use their unchanged binary tests, proving the rational lift. $\square$

### Up to twenty-one labels

Each $c_i$ may also receive a second label. In the algebraic configuration give it another distinct value of $\eta_i$ in the same kernel. On the zero level the fifth coordinate takes the values $4,2,1$ at $p_5,q_j,c_i$ respectively. A signed mean has all four facet coordinates of the same parity. If odd, it must be $c_i$ and the minimum fifth coordinate forces that site alone. If even, the only possible means among the positive combinations have fifth coordinate two or four. At two, some coordinate $j\ne i,5$ must be two, which forces that $q_j$ alone. At four only $p_5$ occurs. A pair at one site is separated by its two different heights. Thus the new configurations remain admissible.

For the rational replacement use the same rule at $c_i$ for $i=2,3,4$. Over $c_1$ put the extra height $(0,1)$. It has $b=1$ as required, so the same argument applies with a separated pair at that center. This extension still preserves eleven of the twelve pairings on the triple relations.

**Exact check.** For the 21-label rational array take the two choices $\eta_i=k(-\ell_{i,2},\ell_{i,1})$ for $k=1,2$ on facets $2,3,4$. Within each facet and each binary level, enumerate nonnegative integral projected means of sum four. For each mean, unite the supports of all its strictly positive barycentric representations by independent projected columns. This gives the maximal positive support, since vertices of the polytope of representing weights have independent supports and one can average them. Discard supports of size below two. Test signed membership by comparing the column Hermite normal forms before and after adjoining the mean to the projected columns of that support. In facet order $1,2,3,4$ the numbers remaining on levels zero and one were $(1,1),(1,0),(1,0),(1,0)$. The first lower support lifted to four columns of rank three with equal opposite sums. The other four supports lifted to independent pairs. The fifth facet had no surviving mean. This check used rational arithmetic.


## A replacement criterion with arbitrary additional labels

Consider the [four-support hypotheses](fourreadings.md#when-one-deletion-does-not-suffice-by-the-rank-test) with failure for the original readings, $\min\delta_i\ge2$ and an occupied common point $B$. Suppose the primary rows are binary and each $T_j$ has a pair at one projected site separated by all three incident readings. We give a sufficient test using the other labels. It permits arbitrary dependencies among them. In particular there is no condition on the locations of the projected means.

Write $o$ for the common label. By the shape theorem each $T_j$ has exactly four labels and its projected line passes through $o$. The pair cannot be at $o$ since $B$ is a singleton. The remaining label is at a third projected position, since three labels at the same site would be collinear in the lift. Call the pair position $q_j$ and the remaining position $p_j$. Write $u_j$ for the oriented height difference of the pair. The four $U_j$ are independent rational lines. No spacing assumption on these positions is required.

### What happens on the triple intersections

The signs $\ell_i u_j$ are precisely the displayed sign table up to row and column signs. Indeed every fully specified two-by-two minor is nonzero by independence of both pairs of vectors. Make the first row and column positive. The remaining two entries in each other row and column are opposite, which leaves only two choices differing by simultaneous reversal of the three lower rows and the first column. Row reversals correspond to complementing binary readings, column reversals to orienting the pairs.

Temporarily complement each reading to vanish at $o$. On $T_j$ it must read one at $p_j$. Otherwise three labels would have the same reading on the lifted plane of $T_j$, hence lie on a line, since the reading separates the pair. In any column with both signs after this normalization, add two incident readings having opposite signs. The sum kills the height image $U_j$, hence is affine in the projected position. It has values $0,1,2$ at $o,q_j,p_j$ respectively. Thus $q_j$ is exactly halfway to $p_j$. At most one column can have all signs equal by the two-by-two minor test.

It follows that **any projected comparison on $R$ uses at most two triples**. Put the origin at $o$ and use the four independent rays as coordinate axes with $q_j$ at coordinate one. On every midpoint axis, a positive weight off the origin forces an integral mean of at least one on that axis, consuming at least half the total weight. Three occupied axes would include at least two midpoint axes, leaving no weight for a third. A support on at most two triples is protected by any replacement on $W$ taking the $u_j$ to pairwise independent vectors. Indeed on two triples the projected relation images lie in the span of their two generators by splitting at $o$. A height basis change takes the old generators to the new ones there, so all remaining differences of the heights are affine in the projected columns. This preserves the full lifted row space on that support.

### Borrowing one reading away from the triples

Return to the displayed sign convention. Use the rational vectors of the eleven-entry construction on $R$, acting on $W$ as in the [linear extension](fourreadings.md#reduction-to-twelve-scalar-entries). Keep $r_2,r_3,r_4$ on their lists. On $J_1$ use a new binary row $b_1$ equal to $r_2$ throughout $J_1\cap J_2$ and constant with value $r_2(o)$ throughout $T_2$. On its remaining labels allow either binary value. Write $b_k=r_k$ for $k=2,3,4$.

These four prescriptions can always be imposed using respectively the new covectors $\ell_2,\ell_2,\ell_3,\ell_4$, up to projected corrections. To see this, first fit the last three readings on $R$ by the unchanged entries. The projected correction for $r_2$ extends to $J_1$ since on the shared triples we use that very reading. On $T_2$ the new covector $\ell_2$ kills the new $u_2$, so the resulting height reading is affine in that line's parameter. Extend its correction to make it constant there. This is compatible because the projected spans of $J_1,J_2$ intersect exactly in the span of $T_3,T_4$, by the four independent axes and the dimension bound three on either facet. The two corrections therefore have a common affine extension. Outside $R$, two distinct incident covectors determine the two heights. On a label of $J_1\cap J_2$ alone the identical equations leave one transverse coordinate free, as on a private label.

**Sufficient test.** For every $k$ and every support $I$ active on $(P,b_k)$ inside $J_k$ which is not contained in $R$, suppose
$$
 \dim\ker_{\mathbb Q}((P,b_k)|_I)=1
$$
and $I$ has a label private to $J_k$ or belonging to just $J_1,J_2$. Then the array has a rational hollow lift with the same populations and eleven of the original twelve pairings.

Indeed the generator of this kernel has no zero entry since positive and integral coefficients differ at every label. Its value on a transverse height involves the indicated free variable with nonzero coefficient. Simultaneous rational choices avoid all these zeros. The resulting columns on each such $I$ are independent. The comparisons contained in $R$ were already excluded, and labels on no mixed list can be handled site by site. This proves the test. $\square$

For larger kernels or fully shared labels, the same fixed covectors allow the [finite linear completion test](fourreadings.md#finite-root-test-and-completion) on every list, using $b_k$ as primary. No parameter search is needed for that version. It can fail if the new binary choices are unsuitable. This construction keeps the eleven entries on the triples. It does not require a prescribed extension of the changed first reading to the other labels.


## When a single binary height suffices for all four lists

This version allows arbitrary surviving kernels under hypothesis (4) of the [deletion theorem](exchange.md#paying-for-the-exceptional-equations-with-at-most-three-labels). It also allows triples with **no repeated site**. Keep the four-support assumptions with failure of the prescribed readings, $\min\delta_i\ge2$ and the common label $o$. Take binary primary rows and complement them to be zero at $o$.

**Theorem.** Suppose at each projected site belonging to several lists the incident binary rows give the same number of ones. Then there is a rational hollow lift. In the preceding paired case the counts agree automatically on $R$, so only sites belonging to exactly two lists need to be checked. In particular, if there are no such sites that case is settled with no further restriction on the private labels.

**Proof.** Let $M$ denote the shared labels. First, for the original rows,
$$
 Z_i\cap\mathbb Q^M=0. \tag{1}
$$
By hypothesis (4) it suffices to check relations supported on $R$. Each $Z_i$ splits by the two levels since every surviving comparison lies on one level. Each level component of a vector supported on $R$ is still supported there and killed by both $P$ and $Y$.

On every triple $T_j$ all incident rows are nonconstant. At most one incident covector kills its nonzero height image, and the counts on each site agree. Thus each row has two labels of each value, since three on one level of a nonconstant affine reading on the lifted plane would be collinear. By the [shape theorem](fourreadings.md#when-one-deletion-does-not-suffice-by-the-rank-test) the four $U_j$ are independent rational lines.

Take a single-level relation in (1). Split it over the three incident triples, making each piece a projected relation by adjusting the coefficient of $o$. This works since the three projected lines are independent modulo the common point, and the adjusted coefficients sum to the original coefficient at $o$ by the constant row. Each piece has zero height image by independence of the $U_j$. But it uses at most two labels on its level and possibly $o$, so at most three labels in all. Three distinct lifted labels are affinely independent by the one-dimensional cap. Every piece therefore vanishes, proving (1).

Now permute labels separately in each list within sites to make the binary readings agree throughout $M$. This gives one global binary height $b$ on the union. Transport $Z_i$ and all its surviving tests by the same permutations on each list. These permutations preserve (1) since they preserve the shared set.

For the complementary height $y$ impose just $yZ_i=0$ on the transported spaces. Any rational entries of $y$ on $M$ extend to each list by (1) and linear extension. The resulting global linear solution space thus projects onto the entire local solution space of each list. Indeed start with any solution on one list, extend its shared entries arbitrarily to $M$, and fill the other lists independently at their private labels.

For each surviving $I$ on $(P,b)$ in $J_i$ choose a projected and binary relation $d$ there with nonzero original height image in the transported ordering. Such a vector exists by the last gain. It is outside the transported $Z_i$, so $yd\ne0$ is attainable on the local space and hence on the global one. Avoid the finite union of these proper subspaces simultaneously. The complementary height now recovers the last row on every surviving support by the [codimension-one kernel argument](patches.md#only-the-remaining-comparisons-impose-equations). Fill sites on no mixed list separately. This proves the theorem. $\square$

The construction may change several of the twelve pairings. In a remaining failure of this binary branch with separated pairs on all four triples, there must be a site outside $R$ on precisely two lists where the two normalized numbers of ones differ. Such a site cannot carry four labels. A four-label site spans the two-dimensional height plane and each binary reading has two labels on each level by the line cap.
