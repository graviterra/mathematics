# A positive mean error in every finite rational model

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

The seven points are the nonzero binary triples. A line is $\{p,q,p+q\}$ and a frame is an independent triple. We use the [finite signed model](../nested-geometry/CRITERION.md) on one nonzero finite-dimensional rational space. In every frame a common splitting displays the three positive singleton flags and the three negative flags of its dual with scores $a,b,c,-a,-b,-c$. Each positive score has mean zero and variance one. We use only pairwise zero covariance within this splitting. The labels and their cuts agree across occurrences. All pairings and squared distances below use the uniform dimension weights of a simultaneous splitting of the two flags being compared.

For each line form the three positive pair totals by leaving out one point at a time. Let $D_{\rm av}$ be the average of the three unordered squared distances on each line, then averaged equally over the seven lines.

**Theorem.** The maximum $D$ over same-sign frame comparisons satisfies

$$
D\ \ge\ D_{\rm av}\ \ge\
\frac{3}{l-k}\left(2-2k-\frac1{4l}
 -\left(\frac1k-\frac1{4l}\right)\frac{\sqrt2}3\right)
\ >\ \frac3{140},
\qquad k=\frac{243}{500},\quad l=\frac{43}{10}.
$$

The displayed expression is approximately $0.02147317$. The kernel-checked arithmetic uses the slightly weaker rational threshold $3/140$. The result needs the negative singleton flags, even though only positive costs enter the average. It imposes no bound on the number of levels or the dimension. In particular, imposing exact independence for all complementary matrix constructions cannot circumvent it.

## 1. Why the average is a frame statistic

Fix a line and an outside point $r$. The functional $u$ annihilating the line and taking value one on $r$ is the same in each of its three frames with $r$. The score-$t$ space of the spectator is intrinsically the intersection of the cuts $P_r\ge t$ and $N_u\ge -t$. These spaces form a direct sum. Each pair-total flag on the line splits across this same direct sum, by the signed frame property. The pair-total cut itself is intrinsic, being the sum of intersections of the two singleton cuts whose levels sum to at least the threshold.

For a comparison of two pair totals, split both simultaneously inside each spectator bin. Adding the spectator shifts both scores by exactly $t$. Their squared differences are unchanged. Thus each of the 21 terms also occurs once for each of the four spectators in the 84 elementary positive frame comparisons. The two averages agree. This step uses no independence between a spectator and a construction on its opposite plane.

## 2. Change the metric once for the whole diagram

Extend scalars to the reals. Ranks of all the finite systems defining sums and intersections stay unchanged. For each real invertible matrix $g$, move every subspace by $g$. For a flag with increasing levels $r_1,\ldots,r_m$ and upper cuts $U_i$, put

$$
S(g)=r_1 I+\sum_{i=2}^m(r_i-r_{i-1})\Pi_{gU_i},
$$

where $\Pi$ denotes Euclidean orthogonal projection. Use the inner product $\operatorname{tr}(A^{\mathsf{T}} B)/n$ on matrices in ambient dimension $n$. Projection overlaps dominate intersection dimensions, so these representatives preserve squared norms, increase pairings weakly and decrease squared distances weakly. The [volume argument](MOMENT.md#balancing-all-fourteen-operators) gives a sequence of common metrics for which the sum of the fourteen singleton representatives tends to zero. The lower bound on the potential follows because the two cuts across any opposite jump are complementary. Choosing different metrics for different comparisons would invalidate the argument.

Take a convergent subsequence of the bounded representatives of all singleton and pair-total flags. Write $P_i,N_j$ for the limiting singleton vectors, $A,B$ for their two means and $a=\|A\|^2$. We have $B=-A$. No additivity of a spectral representative on sums of flags is needed.

## 3. The incidence constraint

An incident point and functional occupy different slots of a dual frame. Their rank pairing is zero, hence $\langle P_i,N_j\rangle\ge0$ on incidence. Set $x_i=P_i-A$ and $y_j=N_j-B$. The sum of squared norms on each side is $7(1-a)$. Sum the incident inequalities and apply Cauchy–Schwarz.

$$
21a\le\sum_j\left\langle\sum_{i\in L_j}x_i,y_j\right\rangle
\le 7\sqrt2(1-a).
$$

Indeed each point is on three lines, each distinct pair on one line, and the $x_i$ sum to zero. Thus the sum of squared lengths of the inner sums is $2\sum_i\|x_i\|^2$. It follows that $a\le\sqrt2/(3+\sqrt2)$. If $m_L$ is the mean of the three positive vectors on a line, the same incidence count gives

$$
b=\mathbb E_L\|m_L\|^2=\frac{2+7a}{9}\le\frac{\sqrt2}{3}.
$$

## 4. Three pair totals demand a larger mean

On one line write $X_0,X_1,X_2$ for its positive singleton vectors and $V_i$ for the limiting representative of the pair total omitting $i$. Put $Y_i=(X_j+X_k)/2$ for its two constituents. The signed frame calculation gives $\|V_i\|^2=2$ and $\langle V_i,Y_i\rangle\ge1$. Let $F$ be the mean of the three $V_i$ and $v$ their mean squared distance from $F$. The mean of the $Y_i$ is $m_L$ and their variance is $(1-\|m_L\|^2)/4$. The average of the three unordered squared distances between the $V_i$ is $3v$, bounded by the rank cost on the line.

For any positive $k,l$, bound twice the inner product of the means using $k$ and that of the centered vectors using $l$. These are the inequalities obtained by expanding two squared norms. This gives

$$
\begin{aligned}
2 &\le 2\,\mathbb E_i\langle V_i,Y_i\rangle\\
  &\le k(2-v)+\|m_L\|^2/k+lv+(1-\|m_L\|^2)/(4l).
\end{aligned}
$$

Average over lines. For our $l>k$ the term in $v$ costs at most $(l-k)D_{\rm av}/3$. The coefficient of $b$ is positive. Substitute the bound in Section 3 and rearrange. Even replacing $\sqrt2/3$ by $47141/100000$ leaves the right side strictly below two if $D_{\rm av}\le3/140$. This proves the theorem.

## 5. Translation to Lean

The [main theorem](lean/TetraStereo/Combinatorics/FanoGap.lean#L1393) is `Graviterra.SignedRank.complementaryGap`. It works with real subspace flags, intersection dimensions, complementary column bases and their orthonormal factorizations. It constructs the potential, proves continuity and a lower bound, differentiates along a curve on the graph of inversion and obtains approximate balance. The theorem assumes no derivative, minimizer, limiting vector or Euclidean overlap inequalities.

Here is how the signed model supplies its algebraic inputs. This translation is a written proof.

1. Label points cyclically by the three-bit masks $1,2,4,3,6,7,5$. The triples $i,i+1,i+3$ modulo seven are the lines, by binary addition. Negative singleton $i$ corresponds to the functional vanishing on that line. Its mask in this order is respectively $4,1,3,7,6,5,2$.
2. For each invertible $g$ with its inverse, take the images of the flags under $g$. Divide the offsets and jumps by $\sqrt n$ for use with unnormalized trace and unnormalized intersection dimension. Order upper cuts by increasing subspace. The signed frame splittings give the point and pair norms, the incident lower bounds and the two constituent lower bounds for every pair. Invertible maps preserve all rank data, including the average cost.
3. For each of the 28 opposite pairs and each jump of raw size $d$, choose basis matrices $U,W$ of the two complementary cuts described in [the volume argument](MOMENT.md#balancing-all-fourteen-operators). Use weight $d/(28\sqrt n)$. The columns concatenate to a basis, so their determinant after any row reindexing is nonzero. For every metric factor $gU=Q R$ and $gW=Q'R'$ by orthonormalizing the columns. Both square factors are invertible. The original bases stay fixed. Their orthonormal factorizations can be chosen independently at each metric.
4. Check the input named `resolve`. For one opposite pair the sum over its jumps of
   $d(QQ^{\mathsf{T}}+Q'(Q')^{\mathsf{T}}-I)$
   is exactly the sum of the two raw spectral representatives. Indeed the two minimum scores sum to the negative of the positive score range, which is $-\sum d$. The other terms are their two projection expansions. Each singleton occurs four times. Thus the sum with the supplied weights equals the sum of the fourteen raw representatives divided by $7\sqrt n$, precisely the residual in Lean. This identity holds separately at every metric.
5. Use Section 1 to take the mean of the 84 elementary positive costs as the bound on the mean line cost. The maximum $D$ is also an admissible bound.

Lean uses a squared residual of at most $10^{-12}$ and rational inequalities in place of the subsequence in Sections 2–3. In the proof of the lower bound on the potential it allows a harmless factorial slack from the determinant expansion. The [scope table](README.md#kernel-replay) separates the kernel result from the application to the original model.
