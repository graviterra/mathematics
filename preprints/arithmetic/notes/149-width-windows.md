# Carrying a forced answer across a change in the product

Research derivation • 14 December 2026 • developed from the Ultra review

In [note 146](146-odd-cells.md) nearby products can have different answers in the continuous model. For actual factors there is a way to carry some of those answers across the boundary. The same three searches work simultaneously for every pair of indices.

## 1. The transfer rule

Assume $N=pq$ with distinct odd primes $p<q$ of common width $w\ge3$. Write $X=2^w$, $b=\operatorname{bitlength}(N)$, $t=N/X^2$. Let $0<\Delta\le w^K/\sqrt X$ for fixed $K$, with a polynomial-size rational representation. Look for either factor within $R=2X\Delta$ of any of
$$
                              X/2,\quad X,\quad \sqrt N .
$$
Each search costs polynomial time. Both factors exceed $\sqrt{N/2}$. At the first two centers use [the univariate small-root bound](08-two-intervals-and-small-roots.md) with radius $O(w^K N^{1/4})$. At the third one can also search the possible integer sums using
$$
                    p+q-2\sqrt N=(p-\sqrt N)^2/p .
$$
The corresponding formula holds for $q$. Thus at most $O(1+w^{2K})$ sums need testing by a discriminant square. A split gives every answer directly.

**If no split is found**, every definite continuous decision at any $t_0$ with $|t-t_0|\le\Delta$ and in the same open length interval also holds for the actual factors at $t$. The intervals are $(1/4,1/2)$ for odd length and $(1/2,1)$ for even length. The normalized value $t_0$ need not itself come from integer factors.

## 2. Proof

First suppose a yes is forced at $t_0$. If a true factor is missed, its reciprocal coordinate $z=X/p$ or $X/q$ must lie outside the feasible open interval at $t_0$. Indeed a miss is an open condition around a true coordinate, so an interior miss could be perturbed to avoid all jump points of the other coordinate. At even length this means $z\ge1/t_0$ and its partner divided by $X$ is $tz\ge t/t_0\ge1-2\Delta$. At odd length $z\le1/(2t_0)$, giving a partner at most $1/2+2\Delta$ after normalization. Both regions were excluded.

For a forced no take $i\le j$. The cases $j<w$ and an index equal to $w$ are independent of $t$. Otherwise use $G=2^{j-w}$ and [the two negative intervals](146-odd-cells.md). Write
$$
      a=\frac{G^2}{(G+1)^2},\qquad
      c=\frac{G^2}{(2G-1)^2},\qquad
      d=\frac{G^2}{(2G-1)^2-1}.
$$

* If $j<2w$ and $t_0\ge a$, a true yes requires $q/X<\sqrt a$. Indeed below the first odd cell in the scaled reciprocal no other available bit can cover that coordinate. Thus $0<q/X-\sqrt t<\sqrt{t_0}-\sqrt t\le\Delta$, since $\sqrt t+\sqrt{t_0}\ge1$. This is in the third window.
* If $j<2w-1$, $i<w$ or $i=j$, and $c\le t_0\le d$, a true yes needs two odd first-level cells at $j$. If $t<c$ the product of the scaled reciprocals exceeds $(2G-1)^2$, so both must lie in the last cell. Then $q/X<\sqrt c\le\sqrt{t_0}$, again in the third window. If $t>d$ their product is below $(2G-1)^2-1$, so the smaller reciprocal must be in an earlier odd cell. Consequently $q/X>G/(2G-2)=2d$ and $p/X<t/(2d)\le1/2+2\Delta$, in the first window. Inside $[c,d]$ the original no already holds.

This exhausts the forced decisions.

For yes, the nested feasible intervals at each length allow the narrowest end of the available range to be tested. With an excluded length endpoint take the one-sided condition, or just use any interior value for a sufficient test. For no it suffices to intersect the allowed range with $[a,\infty)$ and $[c,d]$ when their index conditions hold. Testing only the two ends of the available range may skip the entire second interval.

## 3. A check that distinguishes the two procedures

For $w=12$, $N=5\,332\,013=2179\cdot2447$, $R=128$ and $\Delta=1/64$, neither factor is in a window. Both $(14,14)$ and $(14,15)$ are mixed at the original product. The lower endpoint forces yes for $(14,15)$. For $(14,14)$ both endpoints are mixed. The range contains $[16/49,1/3]$, which forces no at this query. In fact $\lfloor2^{14}/2447\rfloor=6$, while the two floors at 15 are 15 and 13. Higher levels do not contribute.

The [endpoint-only comparison](width-windows.csv) used every distinct same-width prime pair of widths 8 through 12 and $R=2\lfloor\sqrt X\rfloor$. Of 45,632 products, 23,003 had a factor in a window by direct inspection. On the remaining 22,629 products the two artificial endpoints alone added 25,037 yes and 26,472 no decisions on 5,412 products. Every added answer agreed with prime-base carries. The counts omit interior-only gains such as the one just shown. This finite check used the supplied factors for window membership. It tests the transfer argument separately from the algorithm that searches for factors.

## 4. Arbitrary further exclusions

One can retest the continuous model after removing any polynomial number of factor intervals with efficiently comparable endpoints. Work on each remaining open arc with $p<q$. Handle artificial rational cut points that could be integer divisors directly. For a forced yes run the mask of note 146 on each projected interval for each factor. To check whether a yes is possible put $x=2^j/q<y=2^j/p$, so $xy=2^{2j}/N$.

A complete odd unit cell inside the allowed $x$ interval suffices. Its image under $x\mapsto y$ has length greater than one by $|dy/dx|=y/x>1$. It therefore meets an odd cell on an open set. If there is no complete odd cell, the $x$ interval has length at most three. Split at its few integer jumps and those of the lower frequency, and at the bounded number of square thresholds. Where $q$ is covered, test whether any individual phase for $p$ meets an odd cell by endpoint comparisons. The union is all that is needed for local coverage. This costs a bounded number of operations per arc for equal widths.

This argument uses the geometry of the exclusions. It gives no way to delete an arbitrary dense set of false integer divisors with polynomially many arcs.
