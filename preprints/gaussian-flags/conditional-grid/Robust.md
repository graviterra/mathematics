# Stability under errors of sublinear rank

The [eight-outcome obstruction](Obstruction.md) persists when every frame and incidence test has error $o(k)$. The fields, dimensions and representations may vary. No limit of individual normalized ranks is assumed.

## Statement

For each $n$, take a field $F_n$, a positive integer $k=k_n$, a space $V_n$ of dimension $3k$, and a $k$-space $U_h$ for each balanced bit on eight outcomes. Subspaces below may depend on $n$. Suppose that for every frame $(p,q,r)$ and every independent pair $(h,j)$,

$$
3k-\dim(U_p+U_q+U_r)=o(k),\qquad
\dim(U_h+U_j+U_{h+j})-\dim(U_h+U_j)=o(k).
$$

For each matching $M$, take $W_M$ to be the sum of any two of its three coarsening spaces. One may instead take a space of dimension $2k+o(k)$ containing each coarsening space up to codimension $o(k)$. Then the fields are eventually of characteristic two, and

$$
\limsup_{n\to\infty}
\frac1{630}\sum_{\{M,N\}\text{ neighbors}}
\frac{\dim(W_M\cap W_N)}{k}
\le \frac{107}{72}.
$$

Here neighbors agree on two edges. The assumptions allow both bounded and unbounded $k_n$. In fact, after discarding finitely many indices, one can replace the assignment by an exact one with every bit space changed in only $o(k)$ dimensions. A scalar extension of degree at most five suffices, and none is needed over fields with at least 32 elements.

## Exact coordinates modulo small rank

Use the unital ring

$$
\mathcal R=\prod_n M_{k_n}(F_n)\Big/
\{(A_n):\operatorname{rank}(A_n)=o(k_n)\}.
$$

The denominator is a two-sided ideal by rank subadditivity and the product bound. Equality of fixed-size rectangular block matrices over this ring means that the difference of their representatives has rank $o(k)$. Indeed each block rank is at most the total rank, and the total rank is at most the sum of the block ranks. Consequently ranks of equivalent representatives differ by $o(k)$.

A square block matrix of size $t$ is a unit precisely when its representatives have rank $tk-o(k)$. One direction follows by multiplying by a representative inverse. Conversely one can change a matrix by a correction of rank equal to its nullity to make it invertible, by mapping its kernel bijectively to a complement of its image and vanishing on a complement of the kernel. The inverses of these corrected matrices represent an inverse in the quotient. In particular multiplication on either side by a unit preserves ranks up to $o(k)$.

Choose bases of the spaces, writing $B_h$ for the resulting $3\times1$ block column over $\mathcal R$. Each frame matrix $[B_p,B_q,B_r]$ is a unit. For independent $h,j$ we have

$$
B_{h+j}=B_h P+B_j Q
$$

in the quotient. Indeed projecting $B_{h+j}$ to the span of the two other columns changes it by rank $o(k)$ by the incidence assumption. Both coefficients are units. Complete $h,j$ to a frame with $r$. Replacing $h$ by $h+j$ leaves a frame, so in the old coordinates the matrix with columns $(P,Q,0)^t,(0,1,0)^t,(0,0,1)^t$ is invertible. A column operation removes $Q$, proving $P$ invertible. Replacing $j$ instead proves the assertion for $Q$. These facts are unchanged if any column is multiplied on the right by a unit.

The frame chart proof now works using columns and units. To spell out the characteristic issue, normalize the mixed columns for $p+q,p+r$ to $(1,1,0)^t,(1,0,1)^t$ in the coordinates of a frame, changing the axis parametrizations by units. The column for $p+q+r$ has both its first two and its first and last entries equal by the two incidences. This common entry is a unit, so normalize the column to $(1,1,1)^t$. Incidence with $p,q+r$ forces the $q+r$ column to normalize to $(0,1,1)^t$. Expressing $(1,1,0)^t$ in the last two mixed columns for $p+r,q+r$ gives $1+1=0$ in $\mathcal R$. In fields of characteristic different from two the matrix $2I_k$ has rank $k$, which now can occur only finitely often.

After discarding that finite prefix, the [two transverse charts](Obstruction.md#two-transverse-charts-give-a-global-additive-map) give additive columns $D_h$ for all even Boolean classes, with $D_h=B_h G_h$ for a unit $G_h$ whenever $h$ is balanced. Here is the point ensuring that the same argument applies in the quotient. Each mixed column for $x_a+y_b$ can be normalized uniquely to $B_a+C_b R_{a,b}$ in the notation of the two charts, since the two coefficients are units and the columns extend to an invertible frame. On a frame $x_a,y_b,y_{b'}$ the sum of the normalized last two axis columns equals $(C_b+C_{b'})S$ for a unit $S$. Comparing coefficients by an inverse frame gives $R_{a,b}=R_{a,b'}=S$, including the same value for $b+b'$. Interchanging the two charts gives the identical conclusion for the inverses at fixed $b$. Thus the common relative unit exists. No division by a nonunit is used.

## Repairing all frames at once

Choose representatives of the six columns $D_{e_i}$ for a binary basis of the even Boolean classes. Define $D_h$ at each index by their binary linear combination, so additivity now holds exactly. For every balanced $h$, the resulting column differs by rank $o(k)$ from $B_h G_h$ with $G_h$ represented by invertible matrices. In particular the maximum nullity

$$
d_n=\max_{(p,q,r)\text{ frame}}\bigl(3k-\operatorname{rank}[D_p,D_q,D_r]\bigr)
$$

is $o(k)$ because the list of frames is finite. Fix an index and set $d=d_n$. Introduce matrices $P_i,Q_i$ of sizes $3k\times d$ and $d\times k$, with all entries independent indeterminates. Use the corrected columns

$$
D'_{e_i}=D_{e_i}+P_i Q_i,\qquad
D'_h=\sum_i h_iD'_{e_i}.
$$

For any one frame the polynomial $\det[D'_p,D'_q,D'_r]$ is nonzero. Indeed the original frame matrix admits a correction of rank at most $d$ making it invertible, by the kernel and image construction above. Assign the three consecutive column blocks of this correction to $p,q,r$. These three labels are binary independent because a frame takes all eight values. Extend them to a binary basis, prescribe zero corrections on its remaining elements and extend additively. Each resulting correction on an original $e_i$ has image inside the image of the single frame correction, hence rank at most $d$. It can therefore be written as a product $P_i Q_i$ of the indicated sizes. This gives one specialization making that determinant nonzero.

All the frame determinants are thus nonzero simultaneously over the field of rational functions in those indeterminates. A much smaller extension suffices. There are $35\cdot18\cdot8$ ordered frames. Having chosen one bit, a second chooses two outcomes on each half up to complementation. A third splits four pairs up to complementation. Each binary span of a frame has $7\cdot6\cdot4$ ordered bases, all frames. Additivity means that one invertible frame matrix suffices for the whole span, so only 30 determinants are needed.

Their product is a nonzero polynomial of degree at most 30 in each individual indeterminate. Indeed varying one entry of $P_i$ or $Q_i$ varies the frame matrix by a scalar multiple of a matrix of rank at most one, since the same correction appears in each affected column block. Multilinearity in the columns makes its determinant at most linear in that entry. A nonzero polynomial with these individual degree bounds has a nonzero specialization over any field with more than 30 elements, by successive applications of the univariate root bound. Adjoining a root of $t^5+t^2+1$ to $F_n$ gives such a field at degree at most five. Over $\mathbf F_2$ the polynomial has no root and is one modulo $t^2+t+1$, so has no factor of degree one or two and is irreducible. A root therefore generates a 32-element subfield. If $d=0$, no correction or extension is needed.

Set $U'_h=\operatorname{im}D'_h$ for balanced $h$ at a simultaneous nonzero specialization. Every bit occurs in a frame, so these are $k$-spaces. They satisfy every incidence by exact additivity and every frame condition by construction.

Scalar extension preserves the ranks of the original matrices by the criterion using nonzero minors. Since $\operatorname{rank}(D'_h-D_h)\le 6d$, the corrected column differs by rank $o(k)$ from $B_h G_h$. The two maps agree on the kernel of their difference, so $U'_h$ and the original bit space after scalar extension intersect in dimension $k-o(k)$.

## Returning to intersections

For matchings represented by sums of two coarsening spaces, the dimensions of $W_M,W_N,W_M+W_N$ change by only $o(k)$. Each is the rank of a concatenation of at most four columns, and each column changes by rank $o(k)$ after the invertible changes of basis above. Thus their intersection dimensions also change by $o(k)$. For the optional $W_M$ in the statement, any coarsening pair spans dimension $2k-o(k)$ by completion to a frame. Its sum with $W_M$ has dimension $2k+o(k)$ by the containment assumption. The two spaces therefore intersect in codimension $o(k)$ in each, so replacing one by the other changes any intersection dimension by $o(k)$ as well. Applying the exact bound to the repaired assignment and taking the upper limit proves the assertion.

The same upper bound holds for the mean pairing of probability mixtures with $W_M$ defined by coarsening pairs and with vanishing expected normalized frame and incidence errors. The sum of those finitely many nonnegative errors goes to zero in probability. If the expected mean pairing exceeded the bound by a fixed positive amount on a subsequence, its uniform upper bound of two would give probability bounded away from zero of exceeding the bound by half that amount. Selecting such slots with errors tending to zero would contradict the sequence result. This last argument requires common mixture weights across all tests.
