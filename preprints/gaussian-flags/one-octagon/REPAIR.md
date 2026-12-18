# An adaptive two-thirds power bound

Let $X$ have a symmetric finite law with $\mathbb E|X|=1$. On each side of an elementary comparison the two singleton scores are independent copies of $X$. Suppose that in the two-flag splitting the old totals $S,T$ satisfy $\mathbb E|S-T|\le\epsilon$, where $0<\epsilon\le1/2$. Then there is one strictly increasing odd regrading, depending only on the marginal law and the error bound, such that the **mean squared error** of the new pair totals after standardizing the singletons is at most

$$
\sqrt[3]{6912\,\epsilon^2}.
$$

The same regrading works simultaneously for every comparison with this law and bound. This improves the exponent $1/2$ in the fixed-scale square-root estimate. It does not supply the geometry giving small $\epsilon$.

## Proof

For $0<r\le1/2$ set $x=f_r(X)$, where $x+x|x|=rX$. Explicitly,

$$
f_r(X)=\operatorname{sgn}(X)\frac{\sqrt{1+4r|X|}-1}{2}.
$$

The map is odd and strictly increasing, so the singleton flags retain exactly the same subspaces. Their opposite scores remain opposite. Exact independence of the marked subspaces is unchanged. Symmetry gives mean zero. Write $V=\mathbb E x^2$. From $r=\mathbb E|x|+V$ and $r|x|\le (r^2+x^2)/2$ we obtain $r^2/2\le V\le r$.

For $g(x)=x+x|x|$ the elementary estimates

$$
|g(x)-g(y)|\ge |x-y|+(x-y)^2/2,
\qquad |g(x+y)-g(x)-g(y)|\le 2|xy|
$$

follow by comparing signs and by the reverse triangle inequality, respectively. Consequently

* the distance squared between $f_r(S)$ and $f_r(T)$ is at most $2r\epsilon$;
* the distance squared between $f_r(X)+f_r(Y)$ and $f_r(X+Y)$ on either side is at most $4\mathbb E[x^2y^2]=4V^2$ by independence.

These comparisons use three separate splittings. The regraded pair sums may change order. The first comparison uses the old splitting of the two totals, since applying $f_r$ to a whole total preserves its cuts. Each side comparison uses that side's own independent splitting.

If $a,b,c$ are the three distances, with $b$ the middle one, the triangle inequality and $(a+b+c)^2\le4a^2+2b^2+4c^2$ bound the squared distance between the new totals by $32V^2+4r\epsilon$. By continuity choose $r$ with $V^2=r\epsilon/16$. At $r=\epsilon/16$ the upper bound on $V$ gives one sign, and at $r=1/2$ the lower bound gives the other. Then the squared distance divided by $V$ is at most $96V$, and $V^3\le\epsilon^2/128$ by the lower bound on $V$. Cubing gives the stated constant.

The Lean theorem `Graviterra.TailRepair.adaptive` verifies the finite weighted-sum estimate, the choice of scale, strict monotonicity, and oddness. It assumes the distance triangle and the three comparison bounds by their respective finite sums. The interpretation in terms of flag splittings, exact independence and centering by symmetry is a written argument.
