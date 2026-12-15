# Three poles and the limits of changing variables

Research derivation • 14 December 2026

The [trace argument](179-trace-sidon.md) supplies a new measurement in a restricted family. This note asks what could have been achieved using just the earlier variables. It extends [the local converse](105-local-converse.md) to two simultaneous divisibilities and relates rational auxiliaries directly to the [prediction model](170-orientation-moments.md).

## 1. An exact collapse of two-variable interpolation

Take coprime $N,F>1$ and look for $x\mid N$, $x-1\mid F$. Write $q=N/x,e=F/(x-1)$. For $F=N-1$, $t=e-q$ gives $q=1+t(x-1)$ and $q^2+(t-1)q-Nt=0$. The coordinate ring of the two reciprocal variables has relation
$$
                              qe=Ne-Fq.
$$
Every integral polynomial reduces to $c+\sum_{i>0}a_iq^i+\sum_{j>0}b_je^j$. This is unique as a rational function of $x$, by the two distinct poles at 0 and 1. Put $I=(N,q)$ and $J=(F,e)$. The normalized expression lies in $I^mJ^k$ exactly when
$$
 N^mF^k\mid c,\quad N^{(m-i)_+}F^k\mid a_i,\quad
 N^m F^{(k-j)_+}\mid b_j.
$$
Indeed, starting from a multiple of $N^{(m-i)_+}q^i$, every decrease in the $q$ exponent in the reduction costs a factor $N$. This proves the necessary $I$ condition including terms where $q$ disappears. The converse is termwise. Apply the other condition symmetrically, using $I^m\cap J^k=I^mJ^k$ by coprimality.

Restrict the two degrees to $d,f$ respectively, $m\le d,k\le f$. Map $H$ to
$$
               X^d(X-1)^f H(N/X,F/(X-1))/(N^mF^k).
$$
The image is **exactly** the ordinary integral polynomial lattice of degree at most $d+f$ with Taylor constraints at $(0,N)$ and $(1,F)$ of multiplicities $d-m$ and $f-k$. The basis consists of $X^d(X-1)^f$ and
$$
 N^{(i-m)_+} X^{d-i}(X-1)^f,\quad
 F^{(j-k)_+} X^d(X-1)^{f-j}.
$$
The unscaled polynomials are unimodular. Extract successively the first $d$ Taylor coefficients at zero and then the first $f$ at one. Each block is triangular in reverse exponent order with unit diagonal up to sign. The final free coefficient is the leading coefficient. This argument also gives the exact determinant $N^{\binom{d-m+1}2}F^{\binom{f-k+1}2}$. Dividing an evaluation of $H$ by $q^m e^k$ gives the same rational auxiliary as dividing its image by $x^{d-m}(x-1)^{f-k}$. There is no independence gain from adding mixed powers or the variable $t$.

A tempting extra divisor when $F=N-1$ is
$$
                 N-a-a(a-1)t=(x-a)(q+at).
$$
The quotient has only the old poles. More generally for integral constant $a$, if $X-a$ divides $H(X+X(X-1)T,T)$ identically then $H(a+a(a-1)T,T)=0$. Monic division in the first variable forces $N-a-a(a-1)T$ to divide $H(N,T)$. This explains the cancellation in every such universal polynomial identity. An independently measured modulus $M$ with $x-a\mid M$ is different. When coprime to $NF$ and $|a|$ bounded, [note 30](30-mixed-residues.md) adds $(\log |x-a|)^2/\log M$ to the sufficient score.

## 2. The exact main term for a rational norm proof

Let $X\ge2$, $N,F\ge X$ with $NF$ even, and use natural logarithms. Write
$$
 L=\log X,\quad L_0=\log N,\quad L_1=\log F,\quad
 H=(L_0^{-1}+L_1^{-1})^{-1},\qquad
 T=(L-L^2/H)_+ .
$$
Allow rational arguments $z\ne0,1$ satisfying, separately at each prime $\ell$,
$$
 0\le v_\ell(z)\le v_\ell(N),\qquad
 0\le v_\ell(z-1)\le v_\ell(F).
$$
At listed odd primes $r\nmid NF$ require additionally a residue tree avoiding 0 and 1 modulo $r$. Let $A=\sum R_r\log r$ with resistances as in [note 104](104-residue-trees.md).

Let $h(z)$ be any nonzero rational function integral on these local domains and of magnitude below one on a measurable subset of $[X,2X]$ of length at least $\delta X$. Then it has poles only at $0,1,\infty$, of total degree $n>0$, and
$$
                 \boxed{T\le A+\log(n/\delta)+O(1).}                \tag{1}
$$
This applies after substitution and cancellation in any rational formula in the original variables.

For the pole claim, apply the argument of note 105 to a remaining denominator factor $Q$ with $Q(0)Q(1)\ne0$. Exclude the primes dividing these two evaluations, $NF$, the listed primes and the Bézout constant after cancellation. Some new prime divides a nonzero value of $Q$ at an integer avoiding all poles. That integer avoids 0 and 1 at the new prime and the numerator is a unit, a contradiction. A constant would have to be a nonzero integer.

Write $h=G(z)/[z^m(z-1)^k]$, $s=\max(0,\deg G-m-k)$ and $n=m+k+s$. At each pole that is present take the corresponding quantity
$$
                  G(0)/N^m,\qquad G(1)/F^k,\qquad
                  \operatorname{lc}(G).
$$
Each is nonzero and its log absolute value is at least $-nA-\log(n!)-O(n)$. Here are details for the extension from two poles.

* At a listed prime the greedy Newton expansion of note 105 bounds the denominator cost of **every** coefficient of $G$ by $nR_r$ in valuation, because each Newton basis polynomial has integral coefficients. The same holds for evaluation at 0 or 1.
* At other odd primes use all integers excluding 0 and 1 modulo $\ell$. The increasing sequence runs in repeated cycles on the $(\ell-2)\ell^j$ allowed classes modulo $\ell^{j+1}$. The cost is at most $\sum_{j\ge0}\lfloor n/((\ell-2)\ell^j)\rfloor$. Its total weighted sum is at most $\log(n!)+O(n)$ by comparison with $\lfloor n/\ell\rfloor$, summing the $O(n/\ell^2)$ tails and the rounding loss $\sum_{\ell\le n+2}\log\ell=O(n)$. At 2 take $z=2\bmod4$ if $N$ is even and $3\bmod4$ otherwise, at cost $O(n)$.
* At $\ell\mid N$ for the first quantity use $z=N/w$ on all local units $w$. The polynomial $w^nG(N/w)/N^m$ is integral there and has the specified leading coefficient. At $\ell\mid F$ for the second use $w^nG(1+F/w)/F^k$. These costs fit within the same bounds since the full unit set is larger. Each coefficient bound is separate. The estimates are bounds on the denominators of rational numbers.

The Lagrange estimate of note 105 at $n+1$ points of separation at least $\delta X/(2n)$ bounds $|G(0)|,|G(1)|$ and, for $s>0$, $X^n|\operatorname{lc}(G)|$ by $X^{m+k}(C/\delta)^n$. For endpoint evaluation each Lagrange numerator is bounded by $(2X)^n$. Combining estimates gives
$$
 n(A+\log(n/\delta)+O(1))\ge
 \max\big\{sL,\ mL_0-(m+k)L,\ kL_1-(m+k)L\big\}.
$$
Missing terms are nonpositive or zero. The last two have maximum at least $(m+k)(H-L)$. For $L<H$, balancing this against $sL$ gives $nT$. Otherwise (1) is automatic.

**Sufficiency to logarithmic precision.** For polynomial-size explicit data, $b$ the combined bit length, and fixed $C_0$, $T\le A+C_0\log b$ suffices for polynomial-time listing. Use the triangular construction of note 104 in dimension $d$, now with multiplicities $m_i=\lfloor dL/L_i\rfloor$. Row $j$ has leading numerator $N^{(m_0-j)_+}F^{(m_1-j)_+}$. Prescribe the translated Taylor constraints independently modulo the two coprime powers as in note 30. At each listed prime prescribe the local greedy numerator as in note 104. Divide by the product of its greedy denominators. Every evaluation remains an integer multiple of $x^{m_0}(x-1)^{m_1}$. Subdivide into intervals of radius at most $S=\lceil X/b^K\rceil$ for fixed sufficiently large $K$, translating all constraints together and scaling columns by $S^j$. When $X\le b^K$ simply enumerate.

For clarity, let $U$ be the sum of maximum listed depths weighted by prime log. The log determinant divided by $d$, minus the log budget and including the LLL norm loss, is bounded above by
$$
 \frac d2\left(\log S-L^2/L_0-L^2/L_1-A+O(\log b)\right)
             +O(b+U+d).
$$
Indeed the two Taylor terms each contribute $L_i m_i(m_i+1)/(2d)-m_i L$, with at most $O(d)$ lost replacing $X-1$ by $X$. The tree denominator bound is section 1 of note 104, using $\sum_{r\ {\rm listed}}\log r/(r-1)=O(\log b)$ as proved there. Taking $K$ larger than the fixed losses and $d$ a sufficiently large polynomial in $b+U$ gives a strict norm certificate per interval. The construction permits checking the norm directly. In the progression application $F=N-1$ and $X$ within a factor two of $p\le\sqrt N$, the main term is $(\log p/\log N)\log(q/p)+O(1)$, consistent with [note 169](169-order-decoding.md).

## 3. A state-dependent auxiliary is still a prediction

Fix the states $z$ and residues $x_r(z)=B_r^z$ of note 170, avoiding 0 and 1. Allow any list of rational functions of the candidate, with arbitrary coefficients fixed across states. At unlisted primes require the preceding local integrality. For each function $h$ and each listed prime, allow it to claim the full local valuation
$$
 a_r(v)=\min_{\xi\equiv v\bmod r} v_r(h(\xi))
$$
over the local ball. The real success test on a state is $|h(x)|<\prod_r r^{a_r(x_r(z))}$. This is the strongest bound from the specified independent local balls. Normalize $G$ to be integral and primitive at each listed prime by multiplying by supported rational constants. This changes both sides equally.

For $n>0$ one has
$$
       a_r(v)\ge0,\qquad \sum_{v\ne0,1}a_r(v)\le n\,r/(r-1).
$$
In fact let $j$ be the multiplicity of $v$ in the reduction of $G$, possibly zero. The $j$th forward difference of $G(v+rY)$ at zero has valuation $j+v_r(j!)$. The degree-$j$ term has that valuation, lower terms vanish, and all higher differences contain $j!r^{j+1}$ since the differences of monomials at zero are $j!$ times Stirling numbers. Hence $a_r(v)\le j+v_r(j!)$. Sum using primitivity. A constant gives no strict success after normalization by the product formula.

In the proof of (1), the primitive $G$ now costs nothing at listed primes and the real upper bound acquires the success threshold. Consequently on any state covered to fraction $\delta$,
$$
 T\le\sum_r \frac{r\log r}{r-1}\,
        \frac{a_r(x_r(z))}{nr/(r-1)}+\log(n/\delta)+O(1).
$$
This is precisely a profile of note 170, with a bounded change of weights. The function may encode cross-conductor choices and nonlinear tests. Its local valuation budget still has this form.

For full orders and the conductor range of note 170, take $T\ge b^\eta$ with fixed $\eta>0$. If a list of polynomial-degree rational functions covers an inverse-polynomial fraction of the real interval for each of a fixed positive fraction of states, the list size is at least
$$
                      b^{(\eta/\log 2-o(1))\log\log b}.
$$
Indeed for list size $J$ one function covers at least the required fraction divided by $J$. Below the claimed bound $\log J$ is negligible compared with $T$. Apply the moment bound there. This is a statement about simultaneous coverage of abstract states with fixed lists. It does not lower-bound an algorithm using the actual single input to restrict the state set, nor a high-degree circuit, nor a nonlocal measurement like that in note 179.

The [replay guide](REPLAY.md) records 1,200 exact determinants, 24,300 generating products and 6,300 valuation checks.
