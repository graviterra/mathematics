# Every exponential tilt satisfies the same tail bound

Let $\nu$ be any weak limit of normalized finite signed stages with $D_n\to0$ as in [the conditional argument](CONDITIONAL.md). Write
$$
 M(\theta)=\int e^{\theta x}\,d\nu(x),\qquad
 K(\theta)=\log M(\theta),\qquad
 d\nu_\theta(x)=e^{\theta x-K(\theta)}d\nu(x)
$$
where $M$ is finite, using the natural logarithm here. This change of probabilities is an exponential tilt. Denote its mean and standard deviation by $m_\theta,\sigma_\theta$ when finite. Let $\lambda=2^{-25}$.

**Written consequences of rank separation.**

* The domain $I=\{\theta:M(\theta)<\infty\}$ is an open interval containing zero. At every $\theta\in I$,
  $$
  \mathbb E_{\nu_\theta}\exp\!\left(\lambda\frac{|X-m_\theta|}{\sigma_\theta}\right)\le 257/256. \tag{14}
  $$
* The support of $\nu$ has no atom at either endpoint. The [matching argument](MATCHING.md) bounds every individual atom of any tilt by $(9-\sqrt{33})/8$. A weaker estimate below suffices for the endpoint result. The conditional argument separately shows there is at most one atom.
* On $I$ the cumulant function satisfies
  $$
  |K'''(\theta)|\le 2^{32}K''(\theta)^{3/2}. \tag{15}
  $$
  At a finite right endpoint $\beta$ one has $K''(\theta)\ge\lambda^2/(\beta-\theta)^2$. Both $K$ and $K'$ diverge to $+\infty$ there. At a finite left endpoint, $K$ diverges to $+\infty$ and $K'$ to $-\infty$, with the reflected variance bound.

The tilt is taken on the **limiting probability law**. These conclusions do not require realizing the tilted law by new finite stages.

## 1. Why exponential weights are available

Take independent $a,b,c$ of law $\nu$ and put $F=a+b+c$. Equation (11) of [the conditional argument](CONDITIONAL.md) lower bounds movement on any event of the total. For the upper estimate in the same event, multiply the matrix rectangles of [the scale obstruction](ENTROPY.md) on both sides by the total-event projection $E$. The normalized rank changes by $o(1)$ from the one-sided restriction since $[E,A-B]$ has rank $o(N)$. Each deleted row or column now costs only its mass **within** the event. The remaining leakage ranks can still be bounded by the full, unrestricted discrepancy tails. At a fixed positive separation $s$ these go to zero, before any further change of probabilities.

Here is the resulting inequality explicitly. One can first apply any fixed increasing affine change to the coordinates and their corresponding opposite scores. This only rescales the vanishing squared discrepancies by a fixed factor. Use the three cells cut at $-t,t$ with $t>3s>0$, avoiding atoms at $\pm t$ for the moment. For a total event $G=\{F\in S\}$ one obtains
$$
\begin{aligned}
 \tfrac14\Pr(G,\mathrm{cell}(a)>\mathrm{cell}(c))
 \ \le\ &
 4\Pr(G,|a|\ge s,|c|\ge t)\\
 &+8\Pr(G,t-3s\le |a|<t)\\
 &+4\Pr(G,|a|\ge s,|c|\ge s,|a|+|c|\ge t-2s).
\end{aligned} \tag{16}
$$
Indeed, in the block of $A-C$ moving into $c'\ge t$, first discard target rows with $|a'|\ge s$. The remaining rows require the middle $a$ cell. Source columns with $a+c\ge t-2s$ have either one coordinate in $[t-3s,t)$ or both coordinates at least $s$ with sum at least $t-2s$. Discard those columns. The remaining total gap is at least $s$ at fixed $b$, so the negative discrepancy bounds the remaining rank. The second block moves from $c\le-t$ into the middle. Discard source columns with $|a|\ge s$, then target rows with $a'+c'\le-(t-2s)$. This gives the same bound. For $B-C$ reverse signs and interchange $a,c$, using the positive discrepancy. These four estimates use exchangeability within $G$, without any independence assertion conditional on $G$.

At finite stages first take $S$ a finite union of intervals of null limiting boundary mass. The three bad-event upper bounds pass to the limit by the closed-set inequality, allowing possible equality at $s$ and $t-3s$. In the middle term close the interval at $t$ too, which costs nothing since $\pm t$ are not atoms. The movement lower bound uses (10) and (11) with this same $S$. All terms in (16) are finite measures of $S$, so approximation extends (16) to every Borel set. Positive simple combinations and monotone convergence then allow replacement of the indicator of $G$ by any nonnegative integrable weight of $F$.

For $\theta\in I$ the weight $e^{\theta F-3K(\theta)}$ in the original coordinates makes the three coordinates independent with law $\nu_\theta$. This is the step that restores independence. After a common affine change the same weight is still a function of the transformed total. No convergence of exponentially weighted finite-stage probabilities is invoked.

## 2. Applying the exponential barrier and bounding atoms

By [the exponential bound](EXP.md) zero is interior to $I$, and by Hölder's inequality $I$ is an interval. For now take $\theta$ in its interior. Differentiation under the integral is justified by exponential domination from two neighboring parameters. In particular $m_\theta=K'(\theta)$ and $\sigma_\theta^2=K''(\theta)>0$ since the untilted limit has unit variance and tilting preserves null sets.

Apply (16) to the standardized tilt. Write $\tau(t)=\Pr(|a|\ge t)$ in these coordinates. For $s=64$ and $t>3s$ each of the two outer tails has mass at most $1/2$ by the second moment. The larger tail has mass $u\ge\tau(t)/2$. The cell comparison has probability at least $u(1-u)$ by independence. With $p=\tau(s)\le1/4096$, (16) becomes
$$
 \tau(t)/16\le 4p\tau(t)+8\Pr(t-3s\le|a|<t)
    +4\Pr(|a|\ge s,|c|\ge s,\ |a|+|c|\ge t-2s).
$$
This holds for almost every $t$, which suffices for the integration in [the exponential bound](EXP.md). That argument applies with discrepancy zero and gives (14).

For the atom assertion center the tilted law instead at a median and use $s=2^{-12}t$ in (16). Now the outer tails each have mass at most $1/2$ for every $t>0$. Bound the first and third probabilities by $\tau(s)^2$. This gives (5) of [the scale obstruction](ENTROPY.md) without the discrepancy terms, hence
$$
 \mathbb E\min(a^2,c^2)\ge 2^{-32}\mathbb E a^2.
$$
An atom of mass $p>1/2$ is the median. The left side is then bounded above by $\mathbb E[a^2\mathbf 1_{c\ne0}]=(1-p)\mathbb E a^2$. This proves $p\le1-2^{-32}$. If the upper endpoint $x_*$ of the support were an atom, every positive tilt would be available and the tilted mass at $x_*$ would tend to one by dominated convergence applied to $e^{\theta(X-x_*)}$. The lower endpoint is treated by negative tilts.

## 3. Finite boundaries force divergence

Equation (14) implies $M(\theta\pm\lambda/\sigma_\theta)<\infty$ whenever $\theta$ is interior to $I$. If $\beta=\sup I$ is finite this implies
$$
 K''(\theta)=\sigma_\theta^2\ge \lambda^2/(\beta-\theta)^2.
$$
For a fixed interior point $u$ and $u<\theta<\beta$, integration gives
$$
\begin{aligned}
 K'(\theta)&\ge K'(u)+\lambda^2\left(\frac{1}{\beta-\theta}-\frac{1}{\beta-u}\right),\\
 K(\theta)&\ge K(u)+K'(u)(\theta-u)
  +\lambda^2\left(\log\frac{\beta-u}{\beta-\theta}-\frac{\theta-u}{\beta-u}\right).
\end{aligned}
$$
Thus $K,K'$ both diverge. A finite value of $M(\beta)$ would bound $M(\theta)$ by $M(u)+M(\beta)$ along this interval, a contradiction. Reflection proves the left-end claim. Therefore $I$ is open and all results proved in its interior hold throughout. In particular a law whose moment generating function is finite at a finite convergence boundary, even one with divergent derivative there, cannot occur.

## 4. The cumulant inequality

Write $Y=(X-m_\theta)/\sigma_\theta$ in the tilted law. Then $\mathbb E Y^2=1$ and $K'''(\theta)=\sigma_\theta^3\mathbb E Y^3$. Take $B=2^{31}$, so $\lambda B=64$. On $|Y|\le B$ the third absolute moment contributes at most $B$. Since $y^3e^{-\lambda y}$ decreases on $y\ge B$, the rest contributes at most
$$
 B^3 e^{-64}\,\mathbb E e^{\lambda|Y|}
 \le 2^{29}(257/256),
$$
using $e>2$. Their sum is below $2^{32}$, proving (15). Equivalently, the reciprocal tilted standard deviation $1/\sqrt{K''}$ is $2^{31}$-Lipschitz on $I$.
