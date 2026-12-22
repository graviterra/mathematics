# How the order of the positive gains bounds the first joint win

**Graviterra** · Independent composition

[Histories](HISTORIES.md) · [Long delays on pairs](HISTORIES-LONGER.md) · [Research guide](CONVEXITY.md)

Let $T_h(m)$ be the least number of slots needed to beat $m\ge2$ leaves jointly when no pair can be beaten through $h\ge2$ slots. There is no bound on the number of types of probes. With arbitrary real gains the following strengthen the estimates in [the sampling argument](HISTORIES-LONGER.md#2-arbitrary-gains).

* Uniformly, $h^{m/4}\le T_h(m)\le(h^m-1)/(h-1)$.
* For a three-slot prohibition the exponential base is **exactly three**. In fact
$$
 \boxed{\displaystyle e^{-1}3^{m-2}<T_3(m)\le(3^m-1)/2.}
$$
The short proof of the second assertion uses all separations in the ordered list of sampled gains, not just its adjacent pairs. This does not settle the exact integer minimum for $h=3$.

## 1. Sampling and a lower bound for the cost of a pair

Take a winning word of length $n$ and drop any slots winning against nobody. The positive slots then partition by the leaf they beat. Normalize each leaf's total positive gain to one, so its total loss is strictly below one. Independently for each $i$ sample one of its positive slots $U_i$, with probabilities equal to these positive gains. Write $p_i$ for the gain in the sampled slot, and $\ell_{iU_j}$ for the loss on leaf $i$ in slot $U_j$ of another leaf. Put
$$
 Z=\sum_{i\ne j}\ell_{iU_j}/p_j,\qquad
 L=\max_i\log(1/p_i)-\min_i\log(1/p_i).
$$
Taking expectations cancels the sampling probabilities, giving
$$
 \mathbb E Z<m,\qquad
 \mathbb E\sum_i1/p_i\le n,\qquad
 \mathbb E L\le\log n.
$$
The last estimate uses $L\le\log(\sum_i1/p_i)$ and concavity of the logarithm.

Assume $h\ge3$. Put $q=h-1$ and
$$
 c_h=2\sqrt{1-1/\lceil h/2\rceil}.
$$
At separation $x=|\log p_i-\log p_j|$, the two ordered terms for this pair contribute at least
$$
 f_h(x)=\min(c_h,q e^{-x}). \tag{1}
$$

Indeed let $a=\ell_{iU_j}/p_i$ and $b=\ell_{jU_i}/p_j$. Their contribution is $a p_i/p_j+b p_j/p_i$. If $a$ or $b$ is at least $q$, use the second bound. If $ab\ge1$, use the arithmetic-geometric mean inequality. Otherwise $a,b<q$ and $ab<1$. No positive rational $s/t$ of numerator plus denominator at most $h$ lies in $(a,1/b)$, since $s$ copies of $U_i$ and $t$ of $U_j$ would beat both. Both ends therefore lie in $[1/q,q]$ (a zero loss would force the other loss to be at least $q$). Bracket the interval by neighbors $u/v<z/w$ in this list. By the [neighbor calculation](HISTORIES-LONGER.md#3-exact-count-for-constant-positive-gains), $vz-uw=1$ and
$$
 h+1\le u+v+z+w\le uw+vz+2=2vz+1.
$$
Thus $ab\ge uw/(vz)\ge1-1/\lceil h/2\rceil$, proving (1) by the arithmetic-geometric mean inequality.

## 2. Adjacent pairs at any budget

Let $B=h\log h$. For $x\ge0$ we have
$$
 f_h(x)\ge c_h(1-x/\log B).
$$
Indeed the maximum of $e^x(1-x/\log B)$ is $B/(e\log B)\le h/e$. For $h\ge4$, $2h/e\le h-1$ and $c_h\le2$. For $h=3$ use $3\sqrt2/e<2$.

Sort the $m$ sampled numbers $\log(1/p_i)$ and retain just adjacent pairs in $Z$. Their separations sum to $L$. Taking expectations gives
$$
 \log_B n>m-1-m/c_h. \tag{2}
$$
For $m\ge5$ and $h\ge13$ the right hand side is at least $m/4$, since $c_h\ge2\sqrt{6/7}$. For $m\le4$ use $n>h$. For $h\le12$ and $m\ge5$ use $n\ge2^m-1\ge12^{m/4}$ by [the exact two-slot result](HISTORIES.md#3-an-exponential-obstruction-invisible-to-splitting). This proves the uniform claim.

## 3. All pairs at three slots

Set $h=3$. For every integer $j\ge1$ and $x\ge0$ we have
$$
 f_3(x)\ge a_j(1+j\log 3-x),\qquad a_j=2\cdot3^{-j}.
$$
The line is tangent to $2e^{-x}$ at $j\log 3$. Its maximum on the half-line is at zero, and $a_j(1+j\log3)$ decreases with $j$, starting at $\tfrac23(1+\log3)<\sqrt2$. Hence it is also below the other branch.

Write the ordered numbers as $y_1\le\cdots\le y_m$. The separations $y_{i+j}-y_i$ for fixed $j$ sum to at most $jL$, since each consecutive gap occurs at most $j$ times. Grouping all pairs by their index difference gives
$$
 Z\ge \sum_{j=1}^{m-1}a_j\big((m-j)(1+j\log3)-jL\big).
$$
Extending the sum to infinity only adds nonpositive terms. Use $\sum a_j=1$, $\sum j a_j=3/2$ and $\sum j^2 a_j=3$. Thus
$$
 m>\mathbb E Z\ge m-\tfrac32+
       (\tfrac32m-3)\log3-\tfrac32\log n.
$$
This gives $\log n>(m-2)\log3-1$ as claimed. The matching upper growth rate comes from giving each probe gain one on its leaf and loss two on every later leaf. Its minimal simultaneous counts are $1,3,9,\ldots,3^{m-1}$. ∎
