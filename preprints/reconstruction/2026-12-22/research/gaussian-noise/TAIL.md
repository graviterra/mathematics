# A single threshold still detects the obstruction

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

For each of three readings use a high score $Z+U$ or a low score $Z-U$. The formal table places weight $1/2$ on each pattern with one high and two lows, and $-1/2$ on the all-low pattern. Its total weight is one. In the trine example $Z$ is a centered normal of variance $1/2$ and $U=|G|/\sqrt2$ for an independent standard normal $G$.

Let the added errors be $Y_1,Y_2,Y_3$, and write $W=-3Z-\sum_iY_i$. Assume $U,W$ are independent. The errors may be correlated with each other. The **formal weight** of the event that the sum of the three noisy scores is at most $-b$ is
$$
D(b)=\frac{3\Pr(U+W\ge b)-\Pr(3U+W\ge b)}2.
$$
Both probabilities on the right are ordinary. Their signed combination need not be a probability.

## The theorem

Assume $U$ has every real exponential moment and $\Pr(U\ge x)>0$ for every finite $x$. Suppose $\mathbb E e^{tW}<\infty$ for all $t>0$. Then
$$
\boxed{\qquad\forall a\in\mathbb R\quad\exists b>a\quad D(b)<0.\qquad}
$$
See [TailEvent.arbitrarily_deep](TetraStereo/Gaussian/TailEvent.lean). Independent additive Gaussian noise of any fixed finite covariance satisfies the moment condition in the trine model. The Lean theorem takes exponential moments and upper support as hypotheses. It needs no Gaussian density.

The conclusion gives arbitrarily distant witnesses. It leaves open which thresholds are negative between witnesses. Even a large sample could miss the relevant events.

## Proof

Put $h(t)=\mathbb E e^{tU}$ and $m(t)=\mathbb E e^{tW}$. For $x\ge0$ the identity
$$
x^3-4x+4=x(x-2)^2+4(x-1)^2
$$
implies $h(3t)-3h(t)\ge h(t)-4$. Fix $a$. Choose $k$ with $\Pr(W\ge k)>0$, and take $c\ge1$ with $c+k\ge a+1$. Restricting the exponential integrals to these tails gives $h(t)\ge e^{tc}\Pr(U\ge c)$ and $m(t)\ge e^{tk}\Pr(W\ge k)$. For sufficiently large $t$ we therefore have $h(t)>8$ and $h(t)m(t)>2e^{ta}$. Consequently,
$$
\mathbb E e^{t(3U+W)}-3\mathbb E e^{t(U+W)}
=[h(3t)-3h(t)]m(t)>e^{ta}.
$$

For a nonnegative integrable random variable $F$, its mean is the integral over $r>0$ of $\Pr(F\ge r)$. The contribution of $0<r\le e^{ta}$ to the difference of means above is at most $e^{ta}$. At some larger $r$ the first tail probability must exceed three times the second. Take $b=\log(r)/t$.

The same argument at level zero gives a weaker hypothesis for **one** witness. If $U>0$ almost surely, let $r_*$ be the unique positive root of $h(3r)=3h(r)$ from [Sharp.root](TetraStereo/Gaussian/Sharp.lean). Finiteness of $m(t)$ at just one $t>r_*$ suffices for some $b$ with $D(b)<0$. This is [TailEvent.half_line](TetraStereo/Gaussian/TailEvent.lean).

A common probability law reproducing the entire table would have to assign a nonnegative probability to each half-line of the sum. This gives an obstruction in one scalar projection. The [laboratory test](EXPERIMENT.md) uses a different observable because simultaneous access to all three scores is precisely what cannot be assumed.

