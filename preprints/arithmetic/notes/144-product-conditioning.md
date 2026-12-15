# What can a selection of product digits certify?

Research derivation • 14 December 2026

Consider two independent, uniformly sampled, distinct $w$-bit primes. A certificate consists of the bit length of their product and the values at some specified bit positions. It certifies an answer for $(i,j)$ if **all** products of distinct primes of this width matching these observations give that answer. Positions can be high, low, scattered, or chosen adaptively. The certificate may be selected after seeing the whole input, provided the answer follows from the stated data alone.

**Theorem.** There is an absolute $c>0$ such that with probability tending to one as $w\to\infty$, simultaneously for every legal pair of indices and every such certificate of size at most $c\sqrt w/\log w$, the [interval test of note 143](143-width-square.md) already gives every answer certified in this way. In particular the sharp limiting fraction for certification of $(b,b)$ in this model is $0.2672302411\ldots$.

The test can use all the bits in its arithmetic. A computation allowed to read all bits is outside the restriction on certificates. It is the simultaneous conclusion that matters here. Even knowing which sparse pattern would help most on a particular product gives little additional coverage in this asymptotic model. The estimates below are asymptotic and do not give practical threshold widths.

## 1. Transport with the observed bits held fixed

Put $X=2^w$ and $L=\log X$. For a rectangle $R$ inside $(1/2,1)^2$ count ordered prime pairs $(p,q)$ at $(p/X,q/X)$ with $p\ne q$, weighting by $(\log p)(\log q)/X^2$. Denote this measure by $\mu$. Its total tends to $1/4$ and its point weights are asymptotically uniform in relative terms. Swapping the order does not affect the theorem.

Use the [transport estimate of note 145](145-prime-transport.md). For $E=\exp(\eta\sqrt L)$ with sufficiently small fixed $\eta>0$, it applies uniformly to any such rectangle $R$ and its image $R'$ inside the square by $(u,v)\mapsto(\lambda u,v/\lambda)$. It allows up to two distinct prescribed reciprocal bits $\lfloor2^k/p\rfloor\bmod2$ per coordinate at $E^{100000}\le 2^k/X\le X$. For a pattern $T$ fixing at most $K=\lfloor c\sqrt w/\log w\rfloor$ bits of the $2w$-bit padded product and also fixing its actual length, we obtain
$$
 \mu(R'\cap T\cap\{\text{prescriptions}\})
      =2^{-r}\mu(R\cap T)+O(E^{-79}) ,                          \tag{1}
$$
where $r\le4$ is the total number of prescribed reciprocal bits. Length fixes only the top one or two bits in this setting.

Indeed a single product bit condition is a half-interval modulo a power of two. Its normalized finite Fourier coefficients have sum of absolute values $O(w)$ by the geometric progression bound and the harmonic sum. Products of conditions therefore have coefficient norm at most $(Cw)^{K+2}$, by multiplying the Fourier expressions. The total number of patterns also has such a bound for a sufficiently large constant $C$. Take $c$ small enough that each bound is at most $E$, and sum the uniform estimate over frequencies. The same choice works for the three fixed values of $\eta$ used below, by using the smallest one.

Partition the square into $O(E^4)$ rectangles of side at most $E^{-2}$. The probability that the sampled point lies in any rectangle and matching pattern of mass below $E^{-10}$ is $O(E^{-5})$ by a union bound. Consequently outside this exception, *every* pattern matching the sampled product has enough mass in its rectangle to make the left side of (1) strictly positive, for **any** permitted image and bit prescriptions. Uniformity avoids a union bound over the images.

## 2. Two choices of resolution

For any particular $i,j$ call $2^{k-w}$ the frequency of index $k$. Repetitions use the same bit. Among the three choices
$$
                     D=w^{1/100},\quad w^{1/10},\quad w
$$
some $[D,D^{10})$ contains neither frequency, since these ranges are disjoint. Keep the first bits at frequencies below $D$ and every square bit. Treat the other first bits as free. This is a relaxation of the interval test, since $D\le w$. If that test abstains then this coarser model admits both answers in open subintervals, using possibly different assignments to free bits. The extra positive shortcut in note 143 only reduces the set of abstentions.

Separately take three values $E$ starting with $\exp(\eta_0\sqrt L)$ and raising each to the power $100000$ to get the next one. Choose $\eta_0>0$ so small that [note 145](145-prime-transport.md) applies to all three. Again choose a range $[E,E^{100000})$ avoiding both frequencies. Apply the high probability event from section 1 to all three values at once. Eventually even the smallest $E$ exceeds any fixed power of $w$.

This leaves three kinds of digits. Frequencies below $D$ are constant on the coarse intervals. Frequencies from $D^{10}$ to below $E$ will be set by choosing a **real** position within an interval. Those at least $E^{100000}$ will be set by (1) when passing back to **primes**.

## 3. Making room for the desired answers

Write $t=pq/X^2$. For each $D$ let $A_D$ contain $1/2,1$, all interior square jumps and all possible first-bit jumps on $(1/2,1)$ at dyadic frequencies below $D$. It has $O(D)$ elements by a geometric series. The partition on the curve $uv=t$ in coordinate $u$ has endpoints drawn from $A_D$ and $t/A_D$.

Except with probability $O(D^{-2})+o(1)$, $t$ is at distance greater than $D^{-4}$ from every product of two members of $A_D$. Indeed, for fixed $p$ each forbidden product cuts out an interval of length at most $4D^{-4}$ in $q/X$. The one-dimensional estimate (2) of note 145 at modulus one bounds the probability for each such interval by $O(D^{-4})$ plus an exponentially small error. Sum over $O(D^2)$ pairs. Use all three choices of $D$.

Two distinct first-bit jumps are ratios of integers of size $O(D)$ so differ by $\gg D^{-2}$. The same lower bound holds against $1/\sqrt2$ or $1/\sqrt3$ by squaring. Distances on the transformed side are comparable, since $1/4<t<1$. Between opposite sides the product exclusion gives distance at least $D^{-4}$. Thus each nonempty open cell has length $\gg D^{-4}$. The constants are absolute. This argument uses the entire list of frequencies at once.

Take either desired answer in the coarse model, choose a realizing cell, and fix free bits realizing it. It remains to preserve that answer on actual primes with the same observed product digits.

## 4. The intermediate frequencies can be specified on the real curve

On a cell $J$ prescribe any values at the intermediate frequencies from section 2, up to two distinct indices in each coordinate. These specifications hold on a subset of measure
$$
                     2^{-m}|J|+O(D^{-5}\log^4 D)                 \tag{2}
$$
where $m\le4$ counts those specifications. In particular the measure is $\gg D^{-4}$ for large $w$.

For details, set $v=t/u$. At frequency $F=2^{k-w}$ the half-circle arguments are $F/(2u)$ and $Fu/(2t)$. Smooth the half-intervals with Fejér polynomials of order $\lfloor D^{12}\rfloor$ and boundary width $D^{-6}$, as in note 145. A nonconstant term has phase
$$
                           A/u+Bu/t
$$
in cycles, with each nonzero coefficient of magnitude at least $D^{10}/2$ by the divisibility of dyadic frequencies. If $A\ne0$, the second derivative has magnitude $\gg |A|$ and fixed sign. The integral is $O(|A|^{-1/2})$ by removing the interval where the derivative is below $\sqrt{|A|}$ in magnitude and integrating by parts on the rest. If only $B$ is nonzero, integration gives $O(1/|B|)$. The total Fourier coefficient norm is $O(\log^4 D)$. Constant terms require cancellation in each coordinate separately. As in note 145 they give the product of the independent binary-digit means to error $O(D^{-6})$. Bounding the excess of the majorants by the sum of the one-bit majorant-minus-minorant differences proves (2).

There are $O(E)$ jump points in both coordinates combined for all the retained and intermediate bits of this query. Exclude neighborhoods of radius $100E^{-2}$ around these points and the width boundaries on each axis. Their total length along the curve in coordinate $u$ is $O(E^{-1})$, since $u\mapsto t/u$ has derivative bounded away from zero there. Thus a point $(u_*,v_*)$ realizing the desired choices remains with a margin in both coordinates.

## 5. Returning to integer primes

Map the sampled point $(u,v)$ to $(u_*,v_*)$ by $\lambda=u_*/u$. Both scale factors are below two. The image of its rectangle from section 1 stays within the chosen margins, hence preserves the width, square bits and the selected first bits below frequency $E$. The pattern fixes the length $b$ so the same indices remain legal. Prescribe the remaining bits by (1). Its positive mass gives actual distinct primes in the image, matching every observed product digit and realizing the chosen answer.

Do this for both answers. Thus each abstention has witnesses of opposite truth within every allowed pattern matching the input. The exceptional events were independent of the query and of the pattern chosen afterwards. This proves the theorem. A leaf of a deterministic adaptive bit-query procedure fixes just such a pattern. A zero-error answer on the leaf must therefore be among the interval test's decisions. The proof also applies to any pattern used as a sound certificate without specifying a decision tree.

For completeness, taking no product pattern and $\lambda=1$ in note 145 shows asymptotic fairness of a top reciprocal bit on any fixed rectangle. Approximate the regions between the hyperbolas in [note 143, section 4](143-width-square.md) from inside and outside by fixed finite unions of rectangles. Their boundaries have area zero and the prime measure tends to area. This proves the fairness used in the true-answer calculation there.

## 6. Finite exceptions matter

A [separate exhaustive check](width-bits.csv) grouped all equal-width prime pairs of widths 3 through 13 by product length and every choice of up to two product bits. For each product count the distinct unordered queries where some such group is unanimous and the initial interval test abstains. The group test can exploit the full finite list of products.

At width 12 there were 1,607 products with at least one such extra answer out of 32,385. At width 13 there were 1,404 out of 107,416, all with the same query $(14,17)$, length 25 and bits 21 and 23 both zero, numbering the units bit zero. This finite exception prompted the exact continuous calculation of [note 146](146-odd-cells.md). The theorem is asymptotic. It does not exclude either these finite exceptions or stronger computations reading many bits.
