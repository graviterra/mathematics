# A variance bound becomes an exponential tail bound

Consider any finite signed model in [the rank argument](ENTROPY.md). Center and scale the positive score $a$ to mean zero and variance one, with the corresponding change on negatives. Use the resulting squared error $D$. Set $\lambda=2^{-25}$. For every $T\ge0$,

$$
D\,e^{\lambda T}\le 1/16
\quad\Longrightarrow\quad
\mathbb E e^{\lambda\min(|a|,T)}<257/256.
$$

Thus **every weak limit as the error tends to zero has a finite exponential moment** bounded by $257/256$ at this rate for the absolute score. For fixed $T$ the integrand is continuous and bounded. First take the weak limit and then increase $T$ to infinity. The bound in the limit is non-strict. There is no claim that the untruncated exponential moments are uniformly bounded at the finite stages.

## Why the width must stay fixed

The three-cell proof of (5) discards a band proportional to the threshold. Here we keep its width fixed and record the sum of the two large entries instead of paying for every pair above a lower threshold. Write $X=|a|$, $Y=|c|$, $\tau(t)=\Pr(X\ge t)$, $s=64$ and $p=\tau(s)\le1/4096$ by the second moment. For $t>3s$,

$$
\begin{aligned}
\tau(t)/16\ \le\ &4p\tau(t)+8\Pr(t-3s\le X<t)\\
 &+4\Pr(X\ge s,\ Y\ge s,\ X+Y\ge t-2s)+4D/s^2.
\end{aligned}
$$

To check this, both outer tails have mass at most $1/2$ and one has mass at least $\tau(t)/2$. Apply (1) of [the scale proof](ENTROPY.md). In each of its four rectangles the first deletion requires one absolute score at least $t$ and another at least $s$. For the second deletion two signed values below $t$ must sum to at least $t-2s$, after reversing signs where needed. Either one lies in $[t-3s,t)$ or both are at least $s$. The remaining rectangle costs at most $D/s^2$ because every mismatch counted has magnitude at least $s$. Centering at the mean is allowed since only the outer-tail bounds were needed.

## A first crossing is impossible

Put $g(T)=\mathbb E(e^{\lambda\min(X,T)}-1)$. Integrate the inequality against $\lambda e^{\lambda t}\,dt$ on $3s<t\le T$.

* The weighted tail integral up to $T$ is $g(T)$. The initial interval costs at most $e^{3\lambda s}-1$.
* For the boundary term the eligible $t$ lie between $X$ and $X+3s$, truncated at $T$. Its integral is at most $(e^{3\lambda s}-1)(1+g(T))$.
* For the pair term use $t\le 2s+\min(X,T)+\min(Y,T)$. Independence gives a bound of $e^{2\lambda s}(p+g(T))^2$ since $\mathbb E[\mathbf1_{X\ge s}e^{\lambda\min(X,T)}]\le p+g(T)$.

Consequently, writing $g=g(T)$,

$$
(1/16-4p)(g-(e^{192\lambda}-1))
\le 8(e^{192\lambda}-1)(1+g)+4e^{128\lambda}(p+g)^2+
D e^{\lambda T}/1024.
$$

For $0\le T\le 3s$ this holds directly since the left side is nonpositive. At $g=1/256$ the inequality is impossible under the stated error constraint. Use $e^{192\lambda}\le1+1/160000$. Since $g(0)=0$ and $g$ is continuous, it cannot reach that value at any earlier truncation either.

[Lean checks](lean/TetraStereo/Combinatorics/TailBarrier.lean) the exponential estimate, the forbidden value, and the continuity argument for finite weighted scores under the integrated inequality. The rank estimate and integration are written proofs. The same continuity argument works for any probability law satisfying the inequality on every finite interval, by bounded convergence there.
