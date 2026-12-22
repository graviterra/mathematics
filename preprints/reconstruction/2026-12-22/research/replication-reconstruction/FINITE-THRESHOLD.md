# A Gaussian threshold for the largest minimal premise

**Graviterra** · Independent composition

[Finite Helly numbers](FINITE-HELLY.md) · [Probe counts](PROBES.md)

Let $H(d,N)$ be the largest number of rivals needed to hide one candidate minimally on **all** additive words of lengths one through $N$, using $d$ real primitive tests. Minimality means that deleting any rival allows a strict win by the candidate. As in [the empty-polytope reduction](FINITE-HELLY.md#1-reduction-to-empty-polytopes), the same maximum is attainable with all rivals free. The scores may be chosen separately for each budget.

**Theorem.** Let $J_d$ count heads in $d$ independent fair coin tosses. Uniformly over positive integer budgets $N$,
$$
 0\ \le\ \Pr(J_d\le N)-\frac{H(d,N)}{2^d}
 \le\ O\!\left(\frac{\log d}{\sqrt d}\right).
 \tag{1}
$$
In particular, with $\Phi$ the standard normal distribution function,
$$
 \boxed{\displaystyle
 \frac{H(d,\lfloor d/2+s\sqrt d\rfloor)}{2^d}
 \longrightarrow \Phi(2s)\qquad(s\in\mathbb R).}
 \tag{2}
$$

Thus half the asymptotic capacity is reached at $N=d/2+o(\sqrt d)$. The ratio tends to one **if and only if** $(N-d/2)/\sqrt d\to+\infty$. It tends to zero if and only if this expression tends to $-\infty$. These are statements along sequences of dimensions and budgets. No monotonicity of $H(d,N)$ in $N$ is assumed.

The construction also gives the explicit bound
$$
 H(d,N)\ge 2^d-2^{\lfloor d/2\rfloor}-2^{\lceil d/2\rceil-1}+1
 \qquad\text{for }N\ge 2\lceil d/2\rceil-1.
 \tag{3}
$$
In particular the deficit is exponentially small as a fraction of $2^d$ by budget $d$.

## 1. A family of empty polytopes

Write $B(b,k)=\sum_{j=0}^{\min(b,k)}\binom bj$ for $b,k\ge0$. The parity argument in [Finite Helly numbers, Section 2](FINITE-HELLY.md#2-parity-and-the-top-two-layers) gives $H(d,N)\le B(d,N)-1$. We will prove that for every integer $r\ge1$ with $2r-1\le\min(d,N)$,
$$
 \boxed{\displaystyle
 H(d,N)\ \ge\ (2^r-1)2^{r-1} B(d-2r+1,N-2r+2)-2^{r-1}+1.}
 \tag{4}
$$
For $r=1$ the bound is $B(d-1,N)$. Taking $r=\lceil d/2\rceil$ proves (3).

The available frequencies are $c/|c|$ for integral $c\ge0$ of length $1\le |c|=\sum_i c_i\le N$. It suffices to exhibit that many frequencies in convex position whose hull contains no others from this set. We use the integer-coordinate idea of [the two-group construction](FINITE-HELLY.md#5-almost-all-parity-classes-can-occur-at-once), allowing one coordinate to carry the excess length and distributing binary entries among the other coordinates.

Put
$$
 b=d-2r+1,\qquad k=N-2r+2,\qquad t=d-r=b+r-1.
$$
Use $r$ integers $a_1,\ldots,a_r$ and $t$ bits $x_1,\ldots,x_t$. Choose
$$
 K_1=k,\quad K_i=1\ (2\le i\le r),\qquad
 a_i\in\{K_i,K_i+1\},
$$
omitting the choice where **all** $a_i=K_i+1$. Allow any nonzero $x$ with $\sum_{j=1}^b x_j\le k$. Also allow $x=0$ when $r\ge2$ and $a_2=1$. For $r=1$ allow $x=0$ with the sole choice $a_1=k$.

The physical counts are the $r$ entries
$$
 a_1-\sum_{j=1}^b x_j,\qquad
 a_i-x_{b+i-1}\quad (2\le i\le r),
$$
followed by the entire vector $x$. All are nonnegative. The change of coordinates is linear with integral inverse, since the displayed subtractions can be undone from the final entries. The length is $\sum_i a_i$. It lies between $N-r+1$ and $N$, since the omitted all-high choice costs $N+1$.

There are $2^{r-1}B(b,k)-1$ nonzero choices of $x$, each allowing $2^r-1$ choices of $a$. For $x=0$ there are $2^{r-1}$ choices. This gives the count in (4).

### Why the hull is empty and all selected frequencies are extreme

Suppose a physical word of length at most $N$ has frequency in the convex hull. Undoing the normalizations expresses the word as a nonzero nonnegative linear combination of selected count vectors. Use only summands of positive coefficient, and write $\lambda$ for the sum of the coefficients. In the transformed coordinates the resulting $a,x$ are integral.

If $x\ne0$, choose $s$ with $x_s\ge1$. Every selected vector satisfies
$$
 a_i\ge K_i x_s\qquad(1\le i\le r).
$$
Thus the word has $a_i\ge K_i$ for every $i$. At least one of these bounds is an equality, since otherwise the length would be at least $N+1$. For that $i$ we have $x_s=1$ and $a_i=K_i x_s$. This equality holds in each summand, forcing its $s$-th bit to be one because $a_i$ is positive. Hence $\lambda=1$.

If $x=0$, only summands with $x=0$ occur. For $r\ge2$ they all have $a_2=1$, so $\lambda$ is a positive integer. Each summand costs at least $N-r+1>N/2$, forcing $\lambda=1$. For $r=1$ only one ray has $x=0$, which settles that case directly.

When $\lambda=1$ we have an integral convex combination of vertices of a translated unit cube. Each coordinate must be an endpoint of its unit interval, so all contributing vertices coincide. Thus any word in the hull lies on a single selected ray and a combination of distinct selected rays cannot produce even a selected frequency. This proves both emptiness and extremality, including distinctness of the rays. ∎

## 2. The binomial comparison

Put $F_j(u)=\Pr(J_j\le u)$, including $J_0=0$. Dividing (4) by $2^d$ gives
$$
 \frac{H(d,N)}{2^d}\ge
 (1-2^{-r})F_{d-2r+1}(N-2r+2)-\frac{2^{r-1}-1}{2^d}.
 \tag{5}
$$
Couple the shorter coin sequence to the first $d-2r+1$ tosses of the full sequence. Its number of heads is no larger, so the distribution function on the right is at least $F_d(N-2r+2)$. The largest point mass of $J_d$ is $2^{-d}\binom d{\lfloor d/2\rfloor}=O(d^{-1/2})$ by Stirling's formula. Consequently
$$
 0\le F_d(N)-\frac{H(d,N)}{2^d}\le
 2^{-r}+2^{r-1-d}+(2r-2)\max_j\Pr(J_d=j).
$$
Choose $r=\lceil\log_2 d\rceil$ for sufficiently large $d$. If $N<2r-1$, the upper bound $F_d(N)$ itself is at most $(2r-1)\max_j\Pr(J_d=j)$. This proves (1) uniformly.

The number of heads has mean $d/2$ and standard deviation $\sqrt d/2$, so the central limit theorem gives (2). For the two extreme limits, compare the binomial distribution function with its value at any fixed standardized threshold and use (1). For example, if $(N-d/2)/\sqrt d$ stays bounded above along some subsequence, the corresponding normalized Helly numbers stay bounded away from one there.

## 3. Relative accuracy and exponential tails

**Relative accuracy close to half the dimension.** Whenever $\liminf_{d\to\infty}N/d\ge1/2$,
$$
 \frac{H(d,N)}{B(d,N)-1}\longrightarrow1.
 \tag{6}
$$
This includes sequences below the central window where $H(d,N)/2^d$ and $F_d(N)$ both tend to zero. To see it, fix $r$. Replacing $N$ by $N-2r+2$ in $B(d,N)$ is negligible relative to the whole sum. For $N\ge d/2$ this follows from the central mass bound. Along indices with $N<d/2$, we have $N/d\to1/2$, so for every fixed $j\ge0$,
$$
 \binom d{N-j}\big/\binom dN\longrightarrow1.
$$
An arbitrarily large fixed number of trailing layers is therefore comparable in size to the last one, proving its relative contribution tends to zero. Now (5) and the coupling give a lower limit of at least $1-2^{-r}$ for the ratio in (6). Let $r$ tend to infinity.

**Exponential approach to capacity.** Set $\delta=\min(N-d/2,d/2)$ and suppose $\delta\ge4$. Then
$$
 1-\frac{H(d,N)}{2^d}\le 5\exp\!\left(-\frac{\delta^2}{2d}\right).
 \tag{7}
$$
Indeed choose $r=\lfloor\delta/2\rfloor$ in (5). We have $k-b/2=N-d/2-r+3/2\ge\delta/2$. The fair-coin tail satisfies $\Pr(J_b-b/2>u)\le\exp(-2u^2/b)$ for $b>0$ and $u\ge0$, by applying Markov's inequality to the exponential and using $\cosh(s/2)^b\le\exp(bs^2/8)$. This contributes at most $\exp(-\delta^2/(2d))$. The two other errors total at most $2\cdot2^{-r}\le4\exp(-(\ln2)\delta^2/d)$, proving (7).

For all budgets the elementary choice $r=1$ also gives $H(d,N)\ge B(d-1,N)\ge B(d,N)/2$. Thus the logarithm to base two of the parity count already determines $\log_2 H(d,N)$ to within one, while (6) gives a multiplicative estimate in the indicated regime.
