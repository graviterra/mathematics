# A weak test for sparse modular returns would suffice

Research derivation with the independent missing-period agent • 14 December 2026

The agent supplied the shifted target, the affine sampling argument and the improved weighted bound. The reduction below does not assume a Riemann hypothesis. It also identifies a simpler unshifted version under [the generator input of note 186](186-local-support.md). A procedure achieving the required prediction advantage from the arithmetic input remains missing. We give no timing or priority claim.

## 1. The exact promise

Let $N$ be a $b$-bit composite. Given units $z,\beta$ and $1\le T\le 2^b$, put
$$
        H=\{1\le j\le T:\gcd(N,z^j-\beta)>1\}.
$$
A hit concerns at least one prime, regardless of the power of that prime dividing $N$. Only instances with $1\le h=|H|\le b$ require prediction. The procedure must run in polynomial time on all inputs, with arbitrary answers off promise.

Fix $\delta=1/B$ for a positive polynomially bounded integer $B$. Put $\rho=\delta/(8b)$ and $d=\lceil256b/\delta^3\rceil$. Use consecutive primes $\ell>2/\rho$ until their weights $w_\ell=\lfloor\log_2\ell\rfloor$ sum to $W\ge d(b+1)$. This costs polynomial time by the prime number theorem. For uniform $u,v$ in $\mathbb F_\ell$, including $u=0$, set
$$
 I_r=[\, [ur+v]_\ell<\lfloor\rho\ell\rfloor\,],
 \qquad A=\bigvee_{j\in H} I_{[j]_\ell}.
$$
A predictor supplies rational $G_\ell(u,v)\in[0,1]$ of polynomial bit length. We need only
$$
             \sum_\ell w_\ell c_\ell\ge\delta W,\qquad
             c_\ell=|\mathbb E[G_\ell\mid A=1]-\mathbb E G_\ell| .
$$
The sign can change with the prime. A constant answer gets zero credit even if most events are empty. The decoder never evaluates $A$ or its probability. In particular an exact answer to the intersection test suffices with $\delta=1/2$ since $\Pr(A)\le b\rho$.

## 2. Decoding without seeing the secret set

Let $a=\lfloor\rho\ell\rfloor/\ell\in[\rho/2,\rho]$. Distinct indicators are pairwise independent because the two affine values determine $u,v$. Compute every score by enumeration,
$$
 s_\ell(r)=|\operatorname{Cov}(G_\ell,I_r)|/a .
$$
Orthogonality of the centered indicators gives
$$
 \sum_r s_\ell(r)^2\le \frac{1-a}{a}\operatorname{Var}(G_\ell)
   \le\frac1{4a}\le 4b/\delta.
$$
If the hits occupy $m$ distinct residue classes, the expected excess of their indicator sum over $A$ is at most $\binom m2a^2$ by the pairwise bound. Also $\Pr(A)\ge ma-\binom m2 a^2$. Center $G_\ell$ and use its absolute bound 1 to get
$$
 \sum_{j\in H}s_\ell([j]_\ell)
 \ge m c_\ell - 2\binom m2a
 \ge h(c_\ell-\delta/8)-(h-m).
$$
The loss $h-m$ is bounded by the number of colliding pairs. Each pair loses total prime weight at most $b$ by divisibility of its nonzero difference. After summing and averaging over the $h$ hits some fixed $j$ has average score at least
$$
 \delta-\delta/8-\binom h2 b/(hW)\ge 3\delta/4 .
$$

Apply [note 101, section 2](101-weighted-prefix.md) at dimension $d$, radius $2^b$, with multiplicities $m_{\ell,r}=\lfloor4s_\ell(r)/\delta\rfloor$. At this $j$ their weighted sum is at least $2W$. For each prime the sum of squared multiplicities is at most $64b/\delta^3$. Since $\log_2\ell\le2w_\ell$, the binary logarithm of the weighted polynomial norm in that proof is at most
$$
               d(b+1)+128bW/(\delta^3 d)\le 3W/2.
$$
Thus $j$ is an exact integer root. Extract all integer roots and check hits directly by modular exponentiation and gcd. The cost is polynomial. This returns at least one hit on promise even if the individual predicted bits are very inaccurate.

## 3. Why sparse hits suffice for arbitrary composites

Handle primes, perfect powers and trial divisors through $Y=b^8$ first. For each prime base $z\le Y$ take $\beta=1$ and try all dyadic $T$ through $2^b$. The first nonempty dyadic interval ends below twice the smallest local order of $z$. Thus every hit there is a local order, so $1\le h\le b$. Run the decoder for every bound and verify every candidate. Take a proper split whenever possible.

If no split occurs, the hit from the first nonempty interval has gcd $N$. Every local order divides it. Each such order exceeds half of it, so all are equal. This hit is also the exact order modulo $N$, even at repeated factors. Keep the smallest verified full hit from all trials for that base. Every other full hit is a multiple. Denote the resulting integer by $d_z$.

Construct a unit $g$ of order $D=\operatorname{lcm}_z d_z$ simultaneously at every prime and modulo $N$. Merge units $x,y$ of respective orders $R,S$ by taking
$$
    L=\operatorname{lcm}(R,S),\qquad C=\gcd(L,(L/R)^b),\qquad J=L/C.
$$
Each prime power of $L$ on which $S$ has the higher valuation goes entirely into $C$. The others go into $J$, since $L\le N$ by the common local order condition. Thus $C\mid S$, $J\mid R$, and $x^{R/J}y^{S/C}$ has order $L$ by coprimality. This takes no integer factorization.

For every original prime base $\beta\le Y$ use the shifted test $(g,\beta,D)$. In each prime field, the subgroup of order $D$ is unique, so exactly one exponent in $[1,D]$ realizes $\beta$ locally. Hence the promise holds. If the exponents ever differ between primes, **any** hit for that target splits $N$.

They must differ somewhere. Otherwise modulo any two distinct prime factors $p<q$ all small bases belong to the same cyclic subgroup generated by $g$ of size $D\le p-1$. Put $k=\lfloor\log_Y(p^2)\rfloor\ge2$. Products of $k$ distinct prime bases are distinct integers at most $p^2<pq$. For sufficiently large $b$ there are at least
$$
    \binom{\pi(Y)}k\ge(\pi(Y)/k)^k\ge Y^{0.8k}>Y^{(k+1)/2}>p
$$
of them, since $k\le b$ and the prime count is $\gg Y/\log Y$. This contradicts the subgroup size. Bounded small lengths can be handled directly. We have proved a deterministic reduction for arbitrary composites using both types of targets. Complete factorization follows recursively with polynomial total work.

## 4. If only returns to one are accessible

Under [note 186](186-local-support.md), handle the supported part at $N-1$ first. On the unresolved branch choose any $z=a^{N-1}$ at a tested base with $z\ne1\bmod N$. Such a base exists. A proper initial gcd already splits, so assume $\gcd(N,z-1)=1$. Every local order is greater than one and divides $(p-1)/\gcd(p-1,N-1)$. Their joint gcd is 1 by [note 174](174-one-sided.md). They cannot all be equal. At the first nonempty dyadic bound every hit therefore gives a proper split by the preceding argument. In this version $\beta=1$ suffices throughout. This also works without G whenever such a $z$ has been found.

## 5. What was experimentally checked

[Three local checks](sparse-return-scores.csv) used $G$ equal to the exact event flipped whenever $[13u+29v]_{11}<2$, interpreting the field elements by their least nonnegative representatives. These are simulations using the hidden set. For $N=432821$, $z=3$, $\beta=5$, $T=268$, the two hits 56 and 92 gave factors 269 and 1609. Both primes give order 268 at 3 and order 67 at 5. At modulus 613 the scores of these residues exceeded 0.63 while every false score was below 0.117. Each row checks the exact squared-score inequality. No multi-prime interpolation was needed in these local checks. No efficient procedure for producing the bias has been found.
