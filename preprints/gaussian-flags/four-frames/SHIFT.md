# Two shifted grids turn uncertainty into an entropy bound

Assume [the signed frame hypotheses](ENTROPY.md), including independence of the three singleton scores in every frame, with both signs of elementary comparisons bounded by $D$. Write $H$ for Shannon entropy in bits and $v$ for the variance of a singleton with law $\mu$. There exists an **absolute constant** $c_0>0$ such that for every finite model,

$$
 D\ge c_0\,v\,2^{-14H(\mu)}\ge c_0\,v\,K^{-14},
$$

where $K$ is the number of distinct singleton scores. The constant in this argument is not explicit. The [three-cell bound](ENTROPY.md) supplies an explicit alternative with a larger exponent.

The key is to compare two grids of the **same** width, shifted independently. Their common refinement uses cells of many widths. This gives a bound on entropy growth without fixing a refinement ratio.

## 1. Two labels and one direction

Use the diagonal extractions $A,B$ of [the matching proof](MATCHING.md), with increasing cell labels $i$ for $a$ and $j$ for $c$. Work in a coordinate block of $Z$ where the table of pairs $(i,j)$ has at most two occupied entries per row and per column. Its probabilities are taken under the uniform law on basis positions in this block.

The normalized rank of the restriction of $A-B$ to these rows and columns is at most
$$
 \tfrac12\big(H(j\mid i)+H(i\mid j)\big).
$$
In fact, on a common row label $i$ the difference retains only entries between distinct $j$ labels. There are at most two such labels. The matrix allows only the direction of increasing $j$, by triangularity in $c$. Thus there is at most **one** off-diagonal rectangle, with rank at most the smaller of the two counts. For label probabilities $p,1-p$ within that row, their binary entropy is at least $2\min(p,1-p)$ by concavity on each side of $1/2$. Sum the bounds over all row labels. The analogous column contributions have only the direction of decreasing $i$ by triangularity in $a$. Adding proves the bound.

We can also use a table containing approximate labels. First remove all positions with an incorrect label, paying once for rows and once for columns. Every surviving position has its true labels. In particular when source and target have equal $i$ and different $j$, decreasing $j$ remains impossible. For equal $j$ and different $i$, increasing $i$ remains impossible. Each surviving rectangle has rank at most the smaller of its two surviving counts, which is at most the smaller of its two **original** counts in the approximate table. Thus the entropy bound from that full table still applies to the surviving block with the original normalization.

For a law $\lambda$ on the real line with finite entropy at unit mesh let $\bar H_w(\lambda)$ denote the mean entropy of the index of a width-$w$ grid with uniform shift modulo $w$. Grid intervals are half open. Let $i,j$ now be the indices of two independent such shifts applied to the **same** sample of $\lambda$. Entropies are calculated with shifts fixed before averaging. Each cell of one grid overlaps at most two cells of the other. Reflection of the second grid is immaterial since boundaries have zero mass for almost every shift. The expectation of the displayed entropy bound is exactly

$$
 J_w(\lambda)=\int_0^1 2u\big(\bar H_{uw}(\lambda)-\bar H_w(\lambda)\big)\,du. \tag{20}
$$

Indeed this bound equals the joint entropy minus the average of the marginal entropies. Conditional on the offset between grids being $uw$ modulo $w$, the first grid still has uniform shift. Joint cells are the two pieces of lengths $uw,(1-u)w$ of each first-grid cell. For $L=uw$ the contribution of the length-$L$ pieces to the expected entropy is
$$
 \frac1w\int_{\mathbb R} f(\lambda([x,x+L)))\,dx
 = \frac{L}{w}\bar H_L(\lambda),\qquad f(t)=-t\log_2 t,\quad f(0)=0.
$$
This follows by summing over translates and integrating over the shift. The other pieces give the complementary term. Integrate over $u$ to get (20).

## 2. A finite comparison at resolution $w$

Use the notation $a,b,c,h=a+c,Z,A,B$ from [the matching proof](MATCHING.md). In this section $A$ extracts the blocks on a width-$w$ grid of $a$, and $B$ extracts the blocks on an independently shifted width-$w$ grid of $c$. For every $r,w>0$ we claim

$$
 J_w(\mu)\ \ge\ \frac{1-\Pr(|a-c|\le w)}{8}
                 -\frac{4\sqrt D}{r}-\frac{r}{w}. \tag{21}
$$

First, in (10) and (11) of [the conditional rank proof](CONDITIONAL.md), take $E=I$. Both arguments are exact at a finite stage, since no event needs replacing and the ordered partition has only finitely many occupied cells. The two compared labels in (11) use the first grid $i$. Thus
$$
 d(A,B)\ge\Pr(i(a)>i(c))/4\ge (1-\Pr(|a-c|\le w))/8.
$$

To control the other direction, take an independent uniform shift of a grid on $h$ of width $r$. Write $Z_0$ for the block diagonal of $Z$ on this grid. We have
$$
 \mathbb E\,d(Z,Z_0)\le 2\sqrt D/r.
$$
Indeed work at each exact $b$ separately, since $Z$ preserves $b$. For a source bin with upper endpoint $s$, all strictly later target bins together form one rectangle. By (3) of [the scale proof](ENTROPY.md), its rank divided by the whole dimension is at most the mass in the negative total coupling crossing $s+b$ upward in that block. For earlier target bins use the lower endpoint and the positive coupling crossing downward. Ignore shifts with boundary mass, which have measure zero. Sum these ranks over source bins and blocks. For any paired scores the expected number of grid boundaries between them equals their absolute difference divided by $r$. The two mean absolute differences are each at most $\sqrt D$ by Cauchy–Schwarz.

The difference $Z-Z_0$ is still triangular for each of the two original grids. Its block diagonal on either one has rank at most the rank of the difference, by passing to the associated grading of the image. Thus replacing $Z$ by $Z_0$ in both extractions costs at most $4\sqrt D/r$ in expected normalized rank. There is no need for $Z_0$ to be invertible.

In each $h$ bin let $h_0$ be its midpoint. Form the table of the two labels $i(a)$ and $j(h_0-a)$. The second differs from the actual $j(c)$ with probability at most $r/(2w)$ after averaging over its independent shift. Discard the mismatches, paying once for rows and once for columns. Between surviving positions the true labels equal the table labels. The proxy table is formed from two equal-width grids on the same variable, so the two-entry condition in section 1 holds. Thus the expected rank contribution of the surviving rectangles, using the **full** table for the entropy calculation and normalizing by bin size, is at most $J_w$ of the conditional law of $a$ in the bin. The bin-weighted average is at most $J_w(\mu)$. To see this, after reflection the two grids on $a$ are independent uniform shifts for every bin. Couple their shifts identically across bins for purposes of calculating these expectations. For fixed shifts each conditional entropy of one grid label given the other can only decrease on average when the bin is supplied. This proves the assertion without requiring concavity of a difference of entropies.

Combining the entropy bound, mismatch deletions and compression cost gives
$$
 \mathbb E\,d(A,B)\le 4\sqrt D/r+J_w(\mu)+r/w,
$$
proving (21).

## 3. Accumulating all scales

Normalize to mean zero and variance one, leaving the entropy unchanged. The case $v=0$ is immediate. There are absolute $D_0,w_0>0$ such that for $D\le D_0$ and $w\le w_0$,
$$
 \Pr(|a-c|\le w)\le1/6.
$$
Otherwise there would be a sequence with $D,w\to0$ violating the inequality. The standardized laws are tight. Extract a weak limit, which still has variance one by [uniform integrability](CONDITIONAL.md). Its only possible atom has mass at most $(9-\sqrt{33})/8$ by [the matching theorem](MATCHING.md). Independence gives convergence to the product law for the two entries. Bounding by closed strips $|a-c|\le\epsilon$ and then sending $\epsilon$ to zero shows the limiting upper collision probability is at most $((9-\sqrt{33})/8)^2<1/6$, a contradiction.

For $0<L<W$, (20) gives
$$
 \int_L^W J_w(\mu)\,\frac{dw}{w}\le H(\mu)\int_0^1 2u\ln(1/u)\,du=H(\mu)/2.
$$
In fact for fixed $u$ the integral of the entropy difference equals the integral of $\bar H_t$ on $[uL,L]$ minus that on $[uW,W]$, both with measure $dt/t$. Use $0\le\bar H_t\le H(\mu)$.

The [explicit finite bound](ENTROPY.md) already ensures $D>0$. Suppose $D\le D_0$ and $\sqrt D<w_0$. In (21) set $r=2D^{1/4}\sqrt w$, so the two error terms sum to $4(\sqrt D/w)^{1/2}$. Their integral from $\sqrt D$ to $w_0$ is at most eight. This gives
$$
 \frac5{48}\ln\frac{w_0}{\sqrt D}\le H(\mu)/2+8,
 \qquad D\ge w_0^2\exp\!\left(-\frac{48}{5}(H(\mu)+16)\right).
$$
Since $48/(5\ln 2)<14$, one may take $c_0=\min(D_0,w_0^2 e^{-768/5})$. This includes the remaining cases. Restoring variance rescales the squared errors by $v$.

## 4. Conditional information dimension

In the limiting situation of [the conditional proof](CONDITIONAL.md), condition on any event $G$ of the total of positive probability. Put $H_w^*=\bar H_w(a\mid h,G)$ and define $J_w^*$ by (20) with $H_w^*$ in place of the ordinary grid entropy. Then
$$
 \liminf_{w\downarrow0}\frac{H(\lfloor a/w\rfloor\mid h,G)}{\log_2(1/w)}
 \ \ge\ \frac{\ln2}{4}\Pr(a\ne c\mid G).
$$
Indeed fix $r,w>0$ and use the same independent shifts and midpoint proxy as in section 2. At the limit the [conditional rank proof](CONDITIONAL.md) allows compression to the total event $G$ and the $h$ bins at no cost. To spell out the order of limits, first use a finite union of continuity intervals for the total, finitely many $h$ bins and finitely many ordinary cells in both grids, discarding exterior tails. The rank bound uses the smaller counts of the surviving pairs of table entries, which converge after normalization at almost every shift, since all relevant boundaries have zero limiting probability. The resulting count inequalities extend to Borel $G$ by approximation and then to the full grids by exhausting the tails. Apply the entropy bound to the full proxy table in each $h$ bin. As above the averaged mismatch cost is at most $r/w$. Refine the $h$ bins with meshes tending to zero along nested grids with null boundaries. The shifted conditional entropies of one grid given the other and the $h$ bins tend to those given exact $h$, by conditional expectation convergence. Each label has only two possibilities given the other for fixed shifts after reflection, so these increments are bounded by one bit. This gives $J_w^*\ge (1-\Pr(|a-c|\le w\mid G))/8$.
The shifted entropies are finite because the scores have finite second moments under $G$. Integrate from $L$ to 1. The lower bound divided by $\ln(1/L)$ tends to $\Pr(a\ne c\mid G)/8$. In the upper bound on the integral, retain $[uL,L]$ and drop the subtracted term. For $uL\le t\le L$ any width-$L$ cell meets at most $\lceil1/u\rceil+1$ cells of width $t$. Hence
$$
 H_t^*\le H(\lfloor a/L\rfloor\mid h,G)+\log_2(\lceil1/u\rceil+1).
$$
The added term has finite integral against $2u\ln(1/u)\,du$. The upper bound is therefore $H(\lfloor a/L\rfloor\mid h,G)/2+O(1)$, which proves the claim.
