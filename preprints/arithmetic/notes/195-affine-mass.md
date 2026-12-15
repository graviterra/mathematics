# A public polynomial for the complement of a kernel and a gcd average

Research derivation • 15 December 2026

The measurement in [note 194](194-direction-contrast.md) is
$$
 W(\chi)=\sum_{p^e\parallel N}\log_2(p^e)[\chi(p)=0],
 \qquad H(\chi)=2^{W(\chi)} .
$$
Here $\chi$ is an additive character on the units modulo $f$ with values in $\mathbb F_\ell$ for a prime $\ell$ larger than the multiplicities. The conductor is coprime to $N$ and of polynomial magnitude in the intended application. The ordinary period polynomial has rational roots modulo a hidden prime exactly at a hit. We construct a second polynomial with the opposite behavior, up to a controllable probability of error. The construction uses no input factors. It gives a different way to obtain the mass using a **second moment of gcds**, and changes the local period comparison of note 192 to a global one. Both evaluations still have an unresolved cost. [Note 196](196-interval-masses.md) gives an exact deterministic evaluation of the original averages with a smaller but still exponential workload.

## 1. A change of permutation action

Choose a prime $R=1\bmod\ell$ and an element $u$ of order $\ell$ in $\mathbb F_R^\times$. For the general proof take $R>f$ and, for the period gap, $R-1>\ell b$ with $b$ the bit length of $N$. Such primes of polynomial magnitude follow from the prime supply in [note 191](191-cyclotomic-growth.md) for the field of $\ell$th roots of unity by taking a sufficiently large polynomial interval. Treat small prime divisors of $N$ directly first so that primes remaining exceed all required group sizes and the collision bounds below. An example in section 5 uses smaller parameters and direct certificates.

Put $S=\mathbb Z/N$, $B=S[X,T]/(\Phi_f(X),\Phi_R(T))$ and $G=(\mathbb Z/f)^\times\times\mathbb F_R^\times$. An element $g=(a,s)$ sends $(X,T)$ to $(X^a,T^s)$. Its weight is $\lambda(g)=s u^{\chi(a)}$ in $\mathbb F_R^\times$. Over the algebraic closure at every $p\mid N$, the points of $B$ form a free transitive $G$-set by the two primitive roots. Write $[i]_R$ for a least nonnegative residue.

Choose a unit $\beta$ of $B$. In rank $R$ over $B$ use basis $Y_0=1,Y_1,\ldots,Y_{R-1}$ and multiplication
$$
  Y_iY_j=Y_{[i+j]_R}
     \prod_{g\in G}(g\beta)^{
       \left\lfloor\big([i/\lambda(g)]_R+[j/\lambda(g)]_R\big)/R\right\rfloor}.
$$
This formula uses only public products and small integer carries. Indeed, with $e_g=[1/\lambda(g)]_R$ and $H_0=\prod_g(g\beta)^{e_g}$, this is the algebra $C=B[Y]/(Y^R-H_0)$, with
$$
               Y_i=Y^i\big/\prod_g(g\beta)^{\lfloor i e_g/R\rfloor}.
$$
Every division is by a unit. The action of $h\in G$ lifts by $hY_i=Y_{[\lambda(h)i]_R}$ since reindexing the carry product gives exactly that rule. Another action multiplies $Y_i$ by $T^{ij}$ for a parameter $j\bmod R$.

Choose $w\in C$ invariant under the lifted $G$. Its multiplication polynomial $P(Z)=\det_B(ZI-m_w)$ has coefficients in $S$ since it is invariant, and $B^G=S$. The latter equality follows by base changing to split the two separable cyclotomic algebras, or by averaging when $|G|$ is a unit. All ranks, exponent sizes and coefficient bit lengths in this construction are polynomial in $b,f,R$.

Above a fixed point of $B$ in characteristic $p$, the $R$ choices for the image of $Y$ are obtained by multiplication by $T^j$. Label them by $j$. The $p$th power moves the base point by $g_p=(p\bmod f,p\bmod R)$. Compare the powered lift with the lift obtained by $g_p$. At $Y_1$ the powered lift acquires the factor $T^{pj}$, whereas moving a label $k$ by the base action gives the factor $T^{\lambda(g_p)k}$. The two reference lifts differ by a fixed $R$th root of unity. Since $w$ is invariant, Frobenius permutes its values on this fiber by
$$
              j\longmapsto u^{-\chi(p)} j+c_p .
$$
When the discriminant of $P$ is a unit, these are distinct values and the permutation is the complete factor-degree description.

* If $\chi(p)\ne0$ the map has exactly one fixed point and the remaining cycles have length $\ell$.
* If $\chi(p)=0$ it is a translation. A nonzero translation gives one cycle of length $R$, hence no root. The zero translation gives $R$ roots.

The contrast with an ordinary degree-$\ell$ period polynomial is useful. That polynomial has $\ell$ roots at a hit and no roots at a miss. The new polynomial has a guaranteed single root at every miss.

## 2. Supplying the translation

Take independent uniform coefficients for $\beta$ modulo $N$ and condition on its norm being a unit. One can test this by gcd. A nontrivial gcd already splits the modulus. The probability of a nonunit before conditioning is at most $\sum_{p\mid N}|G|/p$ by the field decomposition. The small-prime cutoff makes this less than $1/4$. Fix a prime $p$ with $\chi(p)=0$. The Frobenius order $h$ on $B$ is prime to $R$ since $R>f$, and $p^h=1\bmod R$.

At one base point evaluate $H_0$ in $\mathbb F_{p^h}^\times$ modulo $R$th powers. On the orbit of the identity the values of $g_p^i\beta$ are the $p^i$th powers of one uniform field unit. Their combined exponent modulo $R$ is
$$
                   \sum_{i=0}^{h-1}p^i e_{g_p^i}=h\bmod R.
$$
This is nonzero. The remaining orbits give independent multipliers. Thus the class of $H_0$ is uniform in the group of order $R$. The $h$th iterate of Frobenius on labels is translation by $hc_p$. It fixes a lift exactly when $H_0$ is an $R$th power in that field. Therefore $\Pr(c_p=0)=1/R$.

For a uniform invariant $w$, average a uniform element of $C$ over the group with the inverse of $|G|$. At $p$ the invariant algebra represents the $R$ geometric points with the displayed action. Any two distinct evaluations agree on a proper linear subspace of the invariant algebra over $\mathbb F_p$. Indeed after scalar extension they are distinct coordinate maps. By a union bound, the chance of any collision is at most $\sum_{p\mid N}\binom R2/p$. A cutoff such as $p>8b(|G|+R^2)$ suffices. Reject a nonunit discriminant and resample $w$ while keeping $\beta$ fixed. This preserves the distribution of $\beta$. The construction has expected polynomial cost. No assertion of a deterministic general choice of $\beta$ is made.

At most $b/R$ is the probability that any hit was missed by the translation. Repeating independently and accepting a no-root certificate at any repetition changes the bound to $b/R^k$ for $k$ repetitions, by a union bound over primes after per-prime intersection.

## 3. Measuring the weight without input factor labels

Suppose the translation succeeded at every hit. Write $A=N/H(\chi)$. At a prime of $A$ the unique simple root of $P$ lifts uniquely through every prime power. This follows inductively by adding an unknown multiple of the preceding power and solving a linear equation with nonzero derivative. At primes of $H(\chi)$ there is no root. With $x$ uniform modulo $N$ let $G(x)=\gcd(P(x),N)$. The Chinese remainder theorem gives the following identities.
$$
  \gcd\left(N,\prod_{0\le x<N}P(x)\right)=A,\qquad
  \mathbb E G(x)^2=\prod_{p^e\parallel A}(p^e+p^{e-1}-1/p).
$$
For the second, each local divisibility event at level $1\le j\le e$ has probability $p^{-j}$. Telescope from 1, adding $(p^{2j}-p^{2j-2})p^{-j}$. Consequently
$$
 0\le W(\chi)-\big(\log_2 N-\log_2\mathbb E G^2\big)
    \le (\log_2 e_{\rm nat})\sum_{p\mid A}1/p
$$
where $e_{\rm nat}$ is the base of natural logarithms. The error can be made inverse polynomial by the preliminary cutoff. Even a constant-factor estimate of this moment would be interesting for the coarse contrast in note 194. With several trials the gcd of their product-gcd answers removes unwanted prime supports contributed by the zero translation, since those primes have simple roots at that trial. A trial with extra roots can increase the second moment, so taking a minimum is appropriate for that estimate.

**Sampling limitation.** The probability that any one summand differs from 1 is at most $\sum_{p\mid A}1/p$. For balanced semiprimes with one root-bearing prime $p$, exactly a fraction $1/p$ of summands have $G(x)=p$ and the rest have $G(x)=1$. Independent sampling has probability at most $m/p$ of seeing a single exceptional term in $m$ draws. This applies to the raw sample mean. It does not exclude algorithms that use the coefficients.

## 4. A global period gap with the opposite orientation

Consider the tuple of translates of the class of $Z$ in $S[Z]/P$ by $0,\ldots,R-2$. Let $D$ be the least positive simultaneous period with a preperiod of $b$, so $x^{D+b}=x^b$ for all the entries. This definition discards local nonunits. If every prime is a miss then $D\le N^\ell$. Indeed every residual field has degree at most $\ell$ dividing $\ell$, and $p^{e-1}(p^\ell-1)$ suffices at $p^e$ by lifting. The unit discriminant ensures a product of unramified factors. One can also work modulo $p$ first and lift by successive $p$th powers. A value vanishing in a residual field has $b$th power zero in the corresponding lifted component since $b\ge e$.

If a hit has nonzero translation, $Z$ has degree $R$ there. Assuming $p>R$, the $2^{R-1}$ subset products of its translates are distinct by monic polynomial factorization below degree $R$. Hence $D\ge2^{R-1}>N^\ell$. The single global comparison works here because any hit now makes a long orbit. The original test of [note 192](192-period-gap.md) had a short local orbit at a hit and the global lcm usually hid it. The ability to construct the tuple gives no cheap algorithm for deciding this global comparison.

## 5. Direct measurements on the six earlier inputs

Take $R=f=47$, $\ell=23$ and the quotient by the two signs. The two roots of unity can be identified here. Use $B=S[T]/\Phi_{47}$ with $G=\mathbb F_{47}^\times$, $\lambda(s)=s^3$. The slope $p^{-2}\bmod47$ is 1 precisely at a hit. The preceding action proof is unchanged, and $h$ divides 46. Use $\beta=a+T$ in increasing order from $a=2$ and $w=\sum_{j=1}^{46}Y_j$. Accept the first polynomial with unit discriminant. This finite specialization uses no probability bound. The actions at these small primes were checked directly.

The [public polynomials](affine-polynomials.csv) were computed using multiplication and traces modulo each input. The [public moment calculation](affine-masses.csv) then enumerated $x$ and evaluated $P(x)$ by Horner's rule. No prime factors entered these two steps. The [separate check](affine-periods.csv) used the reference primes to factor $P$ locally and to certify both the period range and the mass. The only observed local degree patterns were $1,23,23$ at a miss and $47$ at a hit. For example at $8149$ the product gcd was 29 and $H=281$. The error of the logarithmic second moment was below 0.1 bit on each of the six examples. Full enumeration took $N$ terms per example.

The general bound $R-1>\ell b$ is unavailable in this small experiment. Here is the stronger direct certificate used instead. Include translates $0,\ldots,282$. At a degree-47 prime $p=281$ or 283 take 23 distinct shifts in a numerator and 23 different shifts in a denominator. The reduced rational functions are distinct. Equality at the selected root would give a polynomial equality after cross multiplication since the degrees are at most 46. This gives the local period lower bound
$$
                    \binom p{23}\binom{p-23}{23}.
$$
At 29 and 31 use the exact joint period on one degree-23 component by stripping factors of $p^{23}-1$. If the two local lower bounds are $a,c$ and the periods divide $U,V$, respectively, the global period is at least $\lceil ac/\gcd(U,V)\rceil$ and at most $\operatorname{lcm}(U,V)$. All four mixed pairs that failed the old global comparison now give a certified long period. The two unmixed pairs give the correct opposite outcomes. These are audits of the comparison with known primes. The moment computation used a different, factor-independent but expensive path.
