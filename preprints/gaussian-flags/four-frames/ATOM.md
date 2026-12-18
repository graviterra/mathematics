# The atom bound improves by using every total event

For a nonconstant limiting law, the [matching estimate](MATCHING.md) on the entire probability space gives a ceiling of about 40.7% for an atom. Using the same estimate for **all** events of the total lowers the ceiling to **less than 37.6968%**. The proof works for every [exponential tilt](TILTS.md) as well.

Translate the only possible atom to zero and write the law as $\nu=p\delta_0+\mu$ with $p>0$ and $\mu$ an atomless measure of mass $q=1-p>0$. The event $a=c$ has positive mass only at $a=c=0$. Thus the last measure inequality in the matching proof gives

$$
\nu^{*3}-p^2\nu\le4\mu^{*3}.
$$

Expanding, the measure $3\mu^{*3}-3p\mu^{*2}-2p^2\mu$ is positive, where positive allows zero. Define $g(y)=3y^3-3y^2-2y$. Taking Fourier transforms and using the total mass of the positive measure gives, for every real $t$,

$$
|g(\widehat\mu(t)/p)|\le g(q/p).
$$

As $q/p>0$, we have $q/p\ge (3+\sqrt{33})/6$. Meanwhile the average of $\operatorname{Re}\widehat\mu(t)$ over $0\le t\le T$ tends to zero. Indeed each nonzero point $x$ contributes $\sin(Tx)/(Tx)$ and $\mu$ has no atom at zero. By continuity, at some frequency $y=\widehat\mu(t)/p$ has real part $91/100$. All three roots of $g$ are real. Each root is at least as far from $y$ as from its real part, so

$$
g(q/p)\ge |g(y)|\ge |g(91/100)|=2.043587.
$$

The polynomial is increasing beyond its largest root and $g(623032/376968)<2.043587$ by rational arithmetic. Therefore $p<376968/1000000$. This is a necessary bound. The presence of any atom in an admissible nonconstant limit remains open.
