# A uniform Fourier bound even after tilting

Let $Y=(X-m_\theta)/\sigma_\theta$ under any [exponential tilt](TILTS.md) of a normalized weak limit, including the original law. Let $\phi(t)=\mathbb E e^{itY}$. Then
$$
 1-|\phi(t)|\ \ge\ 2^{-42}(1-\cos(\pi/8))\,
             \min\{1,(t/(2\pi\,2^{17}))^2\}. \tag{17}
$$
In particular, concentration arbitrarily close to finer and finer arithmetic lattices is impossible. The bound is uniform over tilts and admissible limits. It gives a gap from one at high frequencies and does not assert Fourier decay to zero.

## 1. Near-lattice concentration would remove the rank obstruction

In the coordinates standardized for a chosen tilt, take a grid on the real line with mesh $w$ and any offset. Keep as good the open interval of radius $w/16$ around each cell center. Write $\rho$ for the total probability outside the good intervals under the standardized tilt. For independent $a,c$ of this law,
$$
 \Pr(\mathrm{cell}(a)>\mathrm{cell}(c))/4\le 4\rho. \tag{18}
$$

To see this first avoid atoms at grid and good-interval boundaries. Work **before** tilting, in the same affine coordinates. Use the lower rank bound (10)–(11) of [the conditional argument](CONDITIONAL.md) on a total event $G=\{a+b+c\in S\}$. In the upper estimate use finitely many parent cells and compress to blocks resolving $a+c$ in intervals of width at most $w/8$ as in section 2 there. Delete rows and columns outside the good intervals or in the exterior tails. On the remaining positions in one block, equal $a$ cells imply that $a$ changes by at most $w/8$, hence $c$ by at most $w/4$. The good intervals in different $c$ cells have gaps at least $7w/8$. Thus the $c$ cells agree. The same argument with $a,c$ exchanged makes the two diagonal extractions identical there.

Take the stage limit before expanding the bounded ranges. Deletions outside the good intervals cost at most $4\Pr(G,a\text{ bad})$ by exchangeability inside $G$ and the row and column count. The resulting measure inequality
$$
 \Pr(G,\mathrm{cell}(a)>\mathrm{cell}(c))/4\le 4\Pr(G,a\text{ bad})
$$
extends from null-boundary events to Borel total events. Integrating against the exponential weight of [the tilt argument](TILTS.md) yields (18).

## 2. From rank to characteristic functions

For $w\le 2^{-17}$ the cell containing a median of $Y$ leaves at least $2^{-34}$ mass outside. Indeed in median-centered coordinates $a,c$, set $M=\mathbb E a^2\ge1$. The tilt argument gives $\mathbb E\min(a^2,c^2)\ge 2^{-32}M$. But this expectation is at most $s^2+M\Pr(|c|\ge s)$ for $s=2^{-17}\sqrt M$. The median cell lies within distance strictly less than $s$ of the median. One side therefore has mass at least $2^{-35}$ and at most $1/2$. By independence the left side of (18) is at least $2^{-38}$, giving $\rho\ge 2^{-40}$.

For $|t|\ge t_0=2\pi\,2^{17}$ choose $w=2\pi/|t|$. Set the grid centers at $ty=\alpha$ modulo $2\pi$. Every bad position has $1-\cos(ty-\alpha)\ge1-\cos(\pi/8)$. Hence
$$
 1-\operatorname{Re}(e^{-i\alpha}\phi(t))\ge 2^{-40}(1-\cos(\pi/8)).
$$
All but countably many phases avoid the forbidden atoms, so continuity gives this for every phase. Maximize the real part. For $0<|t|<t_0$ let $k=\lceil t_0/|t|\rceil\le2t_0/|t|$. The inequality $1-\cos(kx)\le k^2(1-\cos x)$, applied after centering the phase at an argument of $\phi(t)$, yields $1-|\phi(kt)|\le k^2(1-|\phi(t)|)$. If $\phi(t)=0$ the inequality is automatic. Combining with the high-frequency bound proves (17).
