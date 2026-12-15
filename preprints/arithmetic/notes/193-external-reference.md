# When a reference can reveal a hidden factor

Research note with the external-reference agent • 14 December 2026

The question was whether a signal from elsewhere could make a concealed arithmetic relationship visible. There are two different experiments. First we compute a genuine correlation entirely from the public product and show exactly why it gives no allocation to the individual factors. Then we show how a coprime external measurement with a shared algebraic constraint can do so. The agent derived the lattice and control results in sections 2–6. Both lattice examples were independently replayed.

## 1. A measurable correlation with no new direction

Use the full-rank character matrix in [note 192](192-period-gap.md). Fix a prime order $\ell$ exceeding the factor multiplicities. Let $P_i=p_i^{e_i}$, and choose a uniformly random linear combination $\chi$ of all the coordinate characters. This distribution uses the whole vector space, unlike the three-term queries in the decoder. Write $x_i=\chi(P_i)$. Full rank makes $(x_i)_i$ uniform on $\mathbb F_\ell^t$. The public reference is $S=\chi(N)=\sum x_i$. We want the event $B$ that at least one $x_i$ vanishes. Only the reference can be evaluated here without further information.

The conditional probability is exactly
$$
   \Pr(B\mid S=s)=1-\frac{(\ell-1)^t+(-1)^t(\ell[s=0]-1)}{\ell^t}.
$$
To prove this count tuples with every coordinate nonzero and sum $s$. The trivial Fourier frequency contributes $(\ell-1)^t$ and each nontrivial one contributes $(-1)^t$ times its phase at $-s$. Divide their sum by $\ell$ for the count and by $\ell^{t-1}$ for the conditional probability.

There is a nonzero contrast. The difference between the conditional probabilities at zero and at any nonzero sum is $(-1)^{t+1}/\ell^{t-1}$. On two primes the public bit $[S=0]$ has conditional mean $1/(2\ell-1)$ given a hit, against unconditional mean $1/\ell$. That is an inverse-polynomial signal for polynomial $\ell$. But every response depending only on $S$ is unchanged when one changes the hidden full-rank decomposition while preserving the sum row. It cannot label which component vanished. In particular this experiment does not satisfy [note 190](190-sparse-returns.md), whose hidden set is fixed while the affine mask varies. Here varying the query changes the tested projection itself.

A necessary control for future experiments of this kind is to subtract the displayed conditional expectation, at a supplied or trial value of $t$. For any function of $S$ alone its covariance with $B-\mathbb E[B\mid S]$ is exactly zero. A remaining correlation could justify further investigation. This statement alone gives no sufficiency threshold.

[Exact enumeration](reference-bias.csv) checked all 19,600 coefficient vectors over four full-rank reference systems at $\ell=7$. The public bit alone achieved signed gaps $-6/91,6/889,-6/7735,6/63217$. At each $s$ we checked the full conditional count. The hidden factor lists selected the small test bases and scored the event. The public statistic itself uses just $N$ and the chosen character.

## 2. Four products with an unknown common displacement

Let $X=2^w$. Take four pairwise coprime integers $N_i\le X^2$ with divisors
$$
                P_i=P+a_i H\ge X/4,\qquad a_0=0,\quad 0\le H\le P\le X,
$$
where the distinct $a_i$ are supplied integers of polynomial bit length. Assume $P$ is a proper divisor of $N_0$. The factors need not be prime. Neither $P$ nor $H$ is supplied. Coprimality forces $\gcd(P,H)=1$.

**Claim.** Under this promise one can recover a proper divisor deterministically in polynomial time. Put $M=\prod_i N_i$, $R=\prod_i P_i$ and take $a=a_i\bmod N_i$ by CRT. Then $R\mid P+aH$. This is a hidden common divisor relation between otherwise coprime products. Set $m=w+4,D=2m-1,K=4096$. Use the homogeneous lattice with basis
$$
             M^{\max(m-j,0)} (U+aV)^j V^{D-j},\qquad 0\le j\le D .
$$
Every row at $(P,H)$ is divisible by $R^m$. Triangularity gives determinant $M^{m(m+1)/2}$.

For each $s=0,\ldots,K$ transform a row $F$ to $G(T)=K^D F(1,(T+s)/K)$. This multiplies the determinant by $K^{D(D+1)/2}$. Apply LLL at parameter $3/4$ and take its first row. At $s=\lfloor KH/P\rfloor$, $T_*=KH/P-s$ is between zero and one, so
$$
 \begin{aligned}
 |F(P,H)|&\le P^D K^{-D}\|G\|_1\\
 &\le\sqrt{2m}\,2^{D/4}X^D K^{-D/2}M^{(m+1)/4}\\
 &\le\sqrt{2m}\,2^{D/4} K^{-D/2}X^{4m+1}
          < (X/4)^{4m}\le R^m .
 \end{aligned}
$$
For the strict inequality substitute $D=2m-1$ and $w=m-4$. Therefore $G(T_*)=0$. List rational roots by polynomial factorization and try the reduced denominator of $(T+s)/K$ by gcd. The correct one is $P$. The transformation is invertible, so the row is nonzero. For the standard LLL and polynomial factorization inputs see [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). The argument is related to [the mixed-agreement lattice](30-mixed-residues.md). No priority claim is made.

## 3. Reducing the number of extra products

Now let $N=PQ$, $\gcd(P,Q)=1$, with both factors in $[X/4,X]$. Swap their names to use $Q\le P$, or reverse the forms in the search.

**Two extra moduli.** Suppose pairwise coprime $N,N_1,N_2$ have $N_i\le X^2$ and $P+a_i Q$ has a divisor $r_i\ge X/4$ in common with $N_i$. For $F=\sum_j c_j U^j V^{D-j}$ impose
$$
             N^{\max(m-j,m-D+j,0)}\mid c_j .
$$
This forces $N^m\mid F(P,Q)$ by the separate $P$ and $Q$ valuations. Its index is $N^{m(m+1)}$. Impose the section 2 lattice at $N_1N_2$ using the two public slopes. The indices multiply by CRT. In the preceding norm argument replace $M$ by $N^2N_1N_2$ and $R$ by $Nr_1r_2$. The bounds $M\le X^8$ and $R\ge(X/4)^4$ still hold. Thus the same procedure recovers a factor.

**One extra modulus.** Suppose instead that $M$ coprime to $N$ satisfies $X^2/16\le M\le X^2$ and the supplied quadratic relation
$$
                 P^2+cPQ+dQ^2=0\bmod M .
$$
Intersect the $N$ lattice with the one spanned by
$$
 M^{m-j}(U^2+cUV+dV^2)^j U^k V^{D-2j-k},
              \quad 0\le j<m,\quad k=0,1 .
$$
Its determinant is $M^{m(m+1)}$ by the distinct leading degrees $2j+k$. The new index is $(NM)^{m(m+1)}$ and $(NM)^m$ divides every evaluation. The same bounds apply. If swapping is undesirable, double the localization range to cover $0\le Q/P\le4$.

There is also a short proof of the last result with broader scope. Put $Y=P^2$. The monic constraints are $Y$ modulo $N^2$ and $Y^2+cNY+dN^2$ modulo $M$, by multiplying the relation by $P^2$. Binary logarithms give the [note 30](30-mixed-residues.md) score
$$
           \frac{(\log Y)^2}{2\log N}+\frac{\log M}{2}
             \ge \log Y + \frac12\log(M/N).
$$
A polynomially small loss in $M/N$ is harmless. Try dyadic radii for $Y$, then integer roots and divisibility. This variant works even for unbalanced and noncoprime complementary factors. The coefficient $d$ in the synthetic test encodes information computed using $P,Q$.

## 4. Two finite recoveries

The [two lattice tests](external-reference.csv) use tiny parameters. In both cases we check the exact observed bound $\|G\|_1P^D/(K^D R^m)<1$ at the recovered solution. The exact ratios can be checked by integer comparisons. Decimals in the table are for display.

* For $a_i=i$ use $4912829,7327273,10200727,13536319$. At $m=4,D=7,K=8$ the shifts $1,2,3$ recover a divisor. At shift 2 the transformed root is $934/2053$. It gives $P=2053,H=630$, and the complementary quotients are $2393,2731,3079,3433$. The bound ratio is $0.308503052723$.
* For $N=6801589$ use $M=7368047$, $c=0$, $d=1434650$. At $m=6,D=11,K=8$ the shifts $4,5,6$ recover a divisor. At shift 4 the root $3172/3313$ gives $P=3313,Q=2053$. Here $R=NM$, and the ratio is $0.689668770375$. The auxiliary modulus equals $3079\cdot2393$. We supplied $d=[-P^2/Q^2]_M$ using the reference factorization.

The search does not take either unknown numerator or denominator. They are used in generating the examples and in selecting the corresponding certificate among successful roots for the table. The second example in particular is a test of **decoding supplied information**. It leaves the source of the information open.

## 5. Why simple derived products fail

Can the other three numbers in section 2 just be shifts of the given one? Take $a_i=i$, $N_0=PQ$ and $N_i=N_0+iC$. The integer $C$ can depend arbitrarily on $N_0$. Then
$$
                P+iH\mid i(C-HQ),\qquad i=1,2,3.
$$
By coprimality the product of the three divisors divides $6(C-HQ)$. This product is at least $X^3/64$ whereas $|6(C-HQ)|\le12X^2$ since $|C|\le X^2$ and $0\le HQ\le PQ$. For $X>768$ we have $C=HQ$, giving a common cofactor $Q>1$, a contradiction.

There is a related rigidity for quadratic shifts $N_i=PQ+iC+i^2D$. Suppose all $P+iH$ and $q_i=N_i/(P+iH)$ belong to $[X,2X)$, and $\gcd(P,3H)=1$. Put $A=q_2-2q_1+q_0$ and $B=q_3-2q_2+q_1$. The third difference of $N_i$ vanishes, giving $PA=(P+3H)B$. Consequently $A=(P+3H)k,B=Pk$ with integral $k$. Since $|A+B|=|q_3-q_2-q_1+q_0|<2X$, we have $k=0$. Thus $q_i=Q+iL$, $C=PL+QH$ and $D=HL$. The discriminant $C^2-4N_0D=(PL-QH)^2$ is already a square. Taking gcds of $(C\pm\sqrt{C^2-4N_0D})/2$ with $N_0$ gives the factors since $\gcd(Q,L)=\gcd(P,H)=1$ by pairwise coprimality. This result is restricted to the indicated box and coprimality condition.

## 6. A control for an unrelated external reference

Take any monic integer polynomial $F$ of degree $h\ge1$ and any modulus $M>1$. The fraction of all residues where $F$ vanishes modulo $M$ is at most
$$
               e(1+\lceil\log M\rceil)^4 M^{-1/h},
$$
where logs in this section are natural. This bound allows repeated roots and arbitrary factorizations of $M$.

At $r^k\parallel M$ let $\delta>0$ be the fraction of roots. For a uniform root $U$ and any fixed $u$,
$$
 \mathbb E\min(v_r(U-u),k)\le
 \sum_{j\ge1}\min(1,r^{-j}/\delta)\le\log_r(1/\delta)+1/(r-1).
$$
For the last inequality sum the geometric tail after the integer part of $\log_r(1/\delta)$ and apply $r^x\le1+(r-1)x$ to its fractional part. Choose $h+1$ roots with repetitions allowed minimizing the sum of these truncated valuations over all pairs. The incident sum at each point is at most its expectation under replacement, hence at most $h(\log_r(1/\delta)+1/(r-1))$. If this is less than $k$ the points are distinct, and each denominator in
$$
               1=\sum_{i=0}^h F(u_i)/\prod_{j\ne i}(u_i-u_j)
$$
has valuation less than $k$. This identity equates leading coefficients under interpolation. Each summand would have positive valuation, a contradiction. Therefore $\delta\le r^{-k/h+1/(r-1)}$. A local fraction of zero is immediate.

Multiply by CRT. For $L=1+\lceil\log M\rceil$, the sum of $\log r/(r-1)$ over prime divisors $r\le L$ is at most $4\log(L!)/L\le4\log L$, using $\lfloor L/r\rfloor\ge L/(2r)$. Above $L$ the sum is at most $\log M/(L-1)\le1$. This proves the claim. Restricting to units costs at most $1+\log_2 M$ by ordering prime divisors and bounding the $i$th one below by $i+1$.

For a binary homogeneous form $B_N$ of degree $t$ monic in its first variable, the polynomial $u^t B_N(u,N/u)$ is monic of degree $2t$. Thus at $M\ge X^t$ coprime to $N$ an unrelated uniform unit $u$ gives a modular pair $(u,N/u)$ satisfying $B_N=0$ with probability at most $O((1+\log M)^5/\sqrt X)$. This is an explicit null model. It makes no uniformity assumption about the actual integer divisor conditional on $N$.

## 7. A counting theorem for references made from the public input

The control in section 6 is artificial. Here is a separate result about actual integer factors, derived by combining elimination with a variant of the counting argument of [note 188](188-polynomial-periods.md). It applies even if the algorithm picks the useful part of a public modulus after seeing the input.

Let $P,Q$ be distinct primes in $[X,2X)$ with $N=PQ$ and $b=\lceil\log_2(4X^2)\rceil$. Fix positive $C,\theta$ and a positive integer $t$. Before the pair is chosen, allow a dictionary of nonzero integer polynomials $F(V)$ and of forms
$$
         B_V(U,W)=U^t+\sum_{j<t}c_j(V) U^j W^{t-j},
                    \qquad c_j\in\mathbb Z[V].
$$
The numbers, degrees and total coefficient lengths are bounded by $b^C$. Let $M$ be **any** positive integer coprime to $N$ supported on primes of nonzero outputs $F(N)$, with arbitrary multiplicities. Use either orientation of the pair.

**Claim.** For some constant $\delta>0$, at most $O(X^{2-\delta})$ ordered pairs admit even one such choice with
$$
                  \gcd(M,B_N(P,Q))\ge X^\theta .
$$
In particular these sources cannot supply the linear or quadratic agreements of section 3 for almost all balanced prime pairs. The claim includes $N\pm1$, powers $N^k\pm1$ of polynomially bounded exponent, arbitrary polynomial-size constants, and products and divisors of those sources. Coefficients of the forms must obey the stated dictionary restriction. Arbitrary modular functions of the input are outside this proof.

**Large common primes.** Multiply the modulus dictionary into one polynomial $F$ and enlarge $C$ by a fixed amount to cover the resulting degrees and lengths. The empty list is trivial. It suffices to treat one form. Set $h=2t$ and
$$
                G(V,U)=U^t B_V(U,V/U)
                     = U^h+\sum_{j<t} c_j(V) V^{t-j} U^{2j}.
$$
Write $Y=X^\gamma$ with $\gamma=\min(\theta/2,1/3)$. If a prime $r>Y$ divides both the proposed gcd and $F(N)$, it divides $G(PQ,P)$ as well. Prime divisors of the content of $F$ number at most $b^C$. For each such prime and fixed $P$ invertible modulo $r$, the polynomial $G(PQ,P)$ in $Q$ has nonzero constant term $P^h$ modulo $r$. It permits at most $\deg_V G$ residue classes, hence at most $\deg_V G\,(X/r+1)$ choices of $Q$.

For remaining primes assume $F$ is nonconstant. Consider the resultant
$$
                 A(U)=\operatorname{Res}_V(F(V),G(V,U)).
$$
It is nonzero because $G$ remains monic in $U$ at each complex root of $F$. Its degree and the bit length of $A(P)$ are polynomial in $b$, as seen from the determinant defining it. There are only polynomially many exceptional integers $P$ with $A(P)=0$. For every other $P$ the common root modulo $r$ forces $r\mid A(P)$ by the resultant identity. Hence only polynomially many $r$ are possible per $P$. Since the reduction of $F$ is nonzero, each permits at most $\deg F\,(X/r+1)$ values of $Q$. This counts $O(\operatorname{poly}(b)(X^2/Y+X))$ pairs in all.

**Small common primes.** If the gcd reaches $X^\theta$ using only primes through $Y$, take a divisor $d$ of it by multiplying prime factors with repetition until $Y\le d\le Y^2$. Necessarily $\operatorname{rad}(d)\mid F(N)$, $d\mid G(N,P)$ and $\gcd(d,N)=1$. Let $\rho(d)$ be the fraction of all residue pairs modulo $d$ satisfying these three conditions. It is multiplicative. At $r^k$ use the bijection $(P,Q)\mapsto(V,U)=(PQ,P)$ on unit pairs. The fraction of all $V$ with $F(V)=0\bmod r$ is at most $\eta_r=\min(1,\deg F/r)$ away from content primes. Use $\eta_r=1$ on content primes. For each $V$, monicity in $U$ gives at most $h$ possible classes modulo $r^{\lceil k/h\rceil}$ containing roots modulo $r^k$. Otherwise choose $h+1$ representatives and apply the interpolation identity of section 6. Each denominator has valuation at most $h(\lceil k/h\rceil-1)<k$. Consequently
$$
               \rho(r^k)\le\eta_r h\,r^{-\lceil k/h\rceil}.
$$
There are at most $4X^2\rho(d)$ pairs in the original box since $d\le X$. Choose fixed $0<s<1/h$ with $Chs<1$. Weight the count by $(d/Y)^s\ge1$ to bound the total by
$$
           4X^2Y^{-s}\prod_{r\le Y}
             \left(1+\sum_{k\ge1}r^{ks}\rho(r^k)\right).
$$
Grouping the inner sum by $\lceil k/h\rceil$ bounds the logarithm of the product by $O_{h,s}(\sum_r\eta_r r^{-1+hs})$. For content primes bound by the sum over the first $\lceil b^C\rceil$ positive integers. For the others sum over integers through $b^C$, then bound the tail by $b^C\sum_{j>b^C}j^{-2+hs}$. Together these give $O_{h,s}(b^{Chs})=o(\log X)$. Thus the count is $X^{2-\gamma s+o(1)}$. Summing over polynomially many forms and both orientations preserves a power saving. The fraction among prime pairs tends to zero by the prime number theorem.

The distinction in this note is operational. A supplied independent congruence can suffice, and even a measurable correlation can give no extra direction. A proposed source has to be tested against an aggregate-only baseline and charged for the information used to generate it.
