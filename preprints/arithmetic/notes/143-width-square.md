# What independent primes still give away

Research derivation • 14 December 2026

The [short descriptions of the gap](139-gap-cost.md) were very rare for ordinary independent primes. There is another regularity. Even if the gap has no useful binary description, the range containing both factors can force a **prime square** to supply a carry. The product specifies how far either factor can move within that range. This gives direct answers for ordinary products without predicting the rapidly varying carry at the prime itself.

The promise throughout is $N=pq$ for distinct odd primes with the same bit length $w\ge3$. The bit length $b$ of $N$ gives $w=\lceil b/2\rceil$ under the promise. Equal widths cannot in general be inferred from $b$ alone. No factor, digit of a factor, or oracle is supplied.

## 1. The entire final row from one comparison

Write $X=2^w$, $M=2^b$, $s=M/N$, $t=N/X^2$, $u=p/X$, $v=q/X$. Thus $1/2<u,v<1$ and $uv=t$. For a prime $p$ set $z=1/u$. The [valuation formula](01-signatures.md) gives the local test for $p\mid C_b$ as the OR of
$$
 \lfloor M/p\rfloor\bmod2,\qquad
 \lfloor M/p^2\rfloor\bmod2 .
$$
There is no third contribution since $p^3>X^2$. The first test can change at a microscopic scale. Forget it for the moment.

| Product length | Feasible $z$ at either prime | Argument at the square | Where the square misses |
|---|---|---|---|
| $2w$ | $(1,s)$ | $z^2$ | $(\sqrt2,\sqrt3)$ |
| $2w-1$ | $(s,2)$ | $z^2/2$ | $(1,\sqrt2)$ |

The intervals follow from $z_p z_q=1/t$ and $1<z_p,z_q<2$. At most one prime misses its square. In the even case the two reciprocals have product $s<2$, so the larger prime always contributes. In the odd case their product is $2s>2$, so the smaller prime always contributes.

**Public rule.** If $b$ is even and $s<\sqrt2$, or $b$ is odd and $s>\sqrt2$, then $N\mid C_b$. Hence $N\mid C_i C_b$ for every $1\le i\le b$. Use the exact comparison $M^2$ versus $2N^2$. This is equivalent to
$$
            t<1/(2\sqrt2)\quad\text{or}\quad t>1/\sqrt2.       \tag{1}
$$
It is the exact condition for the square alone to cover both factors throughout the feasible real interval. Elsewhere a real split missing a square exists. It need not be the actual integer split.

For example the eleven still-unfactored ordinary products in [note 138](138-blind-trials.md) include a48-1, a64-1 and a64-2. Their values of $t$ rounded to five places are 0.32214, 0.82956 and 0.88122. They pass (1) and give $95+128+128=351$ positive decisions. The argument uses their public products and the generation promise.

## 2. A companion index reads a digit of a fixed constant

Suppose (1) fails. For $i=w+c$ with $1\le c$ and $i\le 2w-2$, the other coefficient has only the first-level bit $\lfloor 2^c z\rfloor\bmod2$. It covers every remaining possibility in the table exactly when
$$
 \boxed{\quad \lfloor2^c s\rfloor=\lfloor2^c\sqrt2\rfloor
                         \quad\text{and this integer is odd.}\quad}      \tag{2}
$$
Indeed in the odd case the missing interval is $(s,\sqrt2)$, and in the even case it is $(\sqrt2,\min(s,\sqrt3))$. To be covered, the interval must lie within the single odd cell adjoining $\sqrt2$. The bit at $c=1$ is even. For $c\ge2$ the cell width is at most $1/4<\sqrt3-\sqrt2$, so truncation at $\sqrt3$ cannot help. Neither $s$ nor $\sqrt2$ is dyadic. Compute the latter floor by an integer square root.

Index $w$ always covers both primes. When $b=2w$ the pair $(b-1,b)$ always succeeds as well, since the two square contributions read the two binary digits of an integer in $\{1,2,3\}$. Thus the table, (1), (2) and these exceptions give all last-row guarantees from ignoring the first contribution at $b$ and using the stated companion information. For a512-1 the value $s$ is about 1.40799 and the passing offsets in (2) are 2, 3 and 5. No bit of either hidden prime was used to compute them.

## 3. A polynomial partial algorithm for all pairs

Use the following rule, called the interval test below. It examines both indices $i,j$ and keeps every square contribution. For the first contribution at an index $k$ use
$$
 B_k(u)=\lfloor 2^{k-w}/u\rfloor\bmod2
$$
exactly when $2^{k-w}\le w$, and allow either value otherwise. This includes the constant zero below $w$ and the constant one at $w$. Use the same unknown value twice at repeated indices. Different primes can have independent unknown values in this relaxation.

The range for either normalized factor is
$$
 I_t=(\max(1/2,t),\min(1,2t)).
$$
Let $G$ be the subset of $(1/2,1)$ where any retained bit is one. A guaranteed yes occurs if $I_t\subset G$, ignoring jump points. When no bit was dropped, a guaranteed no occurs if $t$ is outside the product set $G\cdot G$. With a dropped bit a favorable assignment always exists. Otherwise abstain. Also take the positive last-row shortcut (2) even if its companion bit was dropped.

All assertions refer to interiors of intervals between jumps. At the true factor neither $2^k/p$ nor $2^k/p^2$ is integral. For an exact implementation use the coordinate $u^2$. All endpoints are rational. For example first-level jumps have squared coordinates $(2^{k-w}/m)^2$, and the only interior square jumps are $1/2,1/3$. A bad interval $(a,d)$ in squared coordinates intersects the feasible region precisely if $a/4<t^2<d$. Two good intervals $(a,d),(e,f)$ can pair precisely when $ae<t^2<df$. Split or merge neighboring intervals at unused jump points freely, since any strict intersection persists on an open set. The number of intervals is $O(w)$, all arithmetic has polynomial bit length, and testing every pair of intervals suffices. This supplies a polynomial-time partial algorithm for the given width promise.

The [analysis of digit access](144-product-conditioning.md) proves an optimality statement. With probability tending to one on independent equal-width primes, **simultaneously for all pairs of indices**, any test certified by reading at most $c\sqrt w/\log w$ adaptively chosen product bits is already settled by this interval algorithm, for a sufficiently small absolute $c>0$. The interval algorithm itself may read the whole product. The conclusion concerns the information available to the restricted tests.

## 4. How often this happens

For independent uniform distinct $w$-bit primes, $u,v$ converge in distribution to independent uniform points on $(1/2,1)$ by the [prime number theorem](https://dlmf.nist.gov/27.12). Counting both orders gives uniform density 4 on this square. Put $d=1/(2\sqrt2)$ and $r=1/\sqrt2$. Integrating the area below $uv=d$ and above $uv=r$ gives the limiting fraction guaranteed by (1),
$$
    4\{d\log(4d)-d+1/4+1-r+r\log r\}=0.2672302411\ldots .         \tag{3}
$$
This contrasts with the exponentially small frequency of half-width gap descriptions under the same model. In particular asymptotically almost every success of (1) lies outside that short-gap class.

By [note 144](144-product-conditioning.md), (3) is also the sharp limiting fraction on which a zero-error test of the top diagonal $(b,b)$ can give a definite answer in the stated limited-bit model. The upper bound follows because the interval test on this diagonal certifies exactly (1). A matching lower bound uses just $\lceil\log_2 w\rceil$ leading bits, abstaining when the prefix interval crosses a threshold. This loses a vanishing fraction.

The limiting fraction on which the top diagonal is **actually true** is larger. For $a=1/\sqrt3$, the only possibilities for a missing square on the first factor are $a<u<r$ with $v>1/(2u)$ in the even case, and $r<u<1$ with $v<1/(2u)$ in the odd case. The other factor is already covered. The reciprocal parity is asymptotically fair in each of these regions by the estimates in note 144. Two choices of the missing factor cancel the probability $1/2$ of a failed parity. Hence the true yes fraction tends to
$$
 1-4\left\{\int_a^r(1-1/(2u))\,du+
           \int_r^1(1/(2u)-1/2)\,du\right\}=0.7790783171\ldots .   \tag{4}
$$
Equations (3) and (4) distinguish what a method can certify from what is true. They refer to a limiting model of uniform primes, separate from the small finite benchmark.

## 5. Checks

The [public scan](width-public.csv) used only the eleven unrecovered A products from note 138 and their supplied widths. It used all unordered index pairs with repetition. Of 3,499,392 queries, 879,307 have both indices below $w$ or include $w$. The rule gave a further 452 yes and 2,663 no answers, leaving 2,616,970 undecided. The 367 last-row yes answers include the 351 above and overlap the other counts. These are mathematical certificates conditional on the generation promise. There was no independent unlocking or scoring of these new answers.

The [separate exhaustive census](width-census.csv) covered the 13,358 distinct same-width prime pairs at widths 3 through 11. Among 3,025,734 queries it gave 1,214,463 definite answers and 1,811,271 abstentions. There were zero discrepancies against prime-base carries. All 9,807 queries through width 7 were also compared to directly computed binomial coefficients. At width 11 the top diagonal was certified by (1) on 2,385 of 9,316 pairs, and true on 7,260.

A calculation with all input digits can still recover information beyond this theorem. The universal polynomial-time decision problem remains open.
