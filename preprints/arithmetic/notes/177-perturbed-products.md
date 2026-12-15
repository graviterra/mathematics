# Correcting an error in the shifted square

Research derivation • 14 December 2026

The integer branch of [note 176](176-shifted-products.md) survives a growing error in the square relation. The important distinction is what is recovered from the first root. When the square is approximate, that root can identify a divisor of $N-1$ that reveals a factor of $N$. The error itself need never be guessed.

## 1. Two successive recoveries

Use $N=PQ$, $1<P\le Q$, $u=\gcd(P-1,Q-1)$, $P=1+us$, $Q=1+ut$ and $F=N-1$. Take logarithms to base two unless specified. Let $d$ be a positive integer on a public polynomial list of polynomial bit length. For analysis suppose
$$
                      st=d w^2+e,\qquad w>0 .
$$
Define $B=\lfloor\sqrt{N/d}\rfloor$, $M=uw$, $g=M-B$ and
$$
                  G=\gcd(M,F)=u\,\gcd(w,ue+s+t).                       \tag{1}
$$
Indeed $F/u=ust+s+t$, which is $ue+s+t$ modulo $w$. The algorithm is not given $w,u,e,g,G$.

**Sufficient conditions.** For fixed $K$, it suffices that $M$ has polynomial bit length and
$$
\begin{aligned}
           \frac{(\log G)^2}{\log F}
               &\ge\log\max(1,|g|)-K\log b,\\
           \frac{(\log P)^2}{\log N}+\frac{(\log u)^2}{\log G}
               &\ge\log P-K\log b,\qquad G>1 .                        \tag{2}
\end{aligned}
$$
For the first step use the linear test $(F,X+B)$ on $g$ with dyadic radii, also trying both signs. Compute the gcd in (1) at each returned integer. For the second step, $u\mid G\mid F$ and $\gcd(P-1,F)=u$, so the two tests $(N,X),(G,X-1)$ give exact agreements $P,u$. Apply [note 30](30-mixed-residues.md) again and verify all candidates directly. The modulus $G$ can contain an extra factor. The second inequality quantifies the allowed size of that extra factor. Both stages are polynomial in $b$ with the stipulated bounds. In the stated list setting a polynomial cap on the radius can be taken from the first inequality, since $G\le F$ implies $|g|\le Fb^K$.

If $G=u$, a particularly simple sufficient second condition is $u\ge N^{1/4}/b^K$ by $\beta(1-\beta)\le1/4$ for $\beta=\log_N P$. One can also use $x=(P-1)/u$ and the single linear test at $N$ made monic with $u^{-1}$. In the balanced range there is often an even simpler exact recovery. Since
$$
                       P+Q\equiv N+1\pmod{u^2},
$$
the least nonnegative residue gives $P+Q$ outright if $P+Q<u^2$. If $P+Q$ is bounded by a fixed polynomial times $u^2$, try that many lifts. The quadratic discriminant check verifies a split. The algorithm can try this shortcut with every candidate $G$ without knowing whether $G=u$.

## 2. An explicit growing error range

The exact difference of squares gives
$$
   \left|\sqrt{N/d}-M\right|
       =\frac{|u^2 e+P+Q-1|}{d(\sqrt{N/d}+M)}
       \le\frac{u^2|e|+P+Q}{\sqrt{Nd}}.                              \tag{3}
$$
Write $\gamma=\log_N u$. Since $G\ge u$, the first condition in (2) holds with polynomial slack when
$$
     1/2-\beta\le\gamma^2,\qquad
              |e|\le \sqrt d\,N^{1/2-2\gamma+\gamma^2}.                \tag{4}
$$
A factor polynomial in $b$ in the second bound or a fixed logarithmic loss in the first is harmless. For equal-width factors and $\gcd(w,ue+s+t)=1$, the sufficient range
$$
               1/4\le\gamma<1-1/\sqrt2
$$
allows a positive power of $N$ in the error for $d=1$, bounded away from zero on any closed subinterval below the upper endpoint. At $\gamma=0.27$ the error exponent is $0.0329$. There is no upper cutoff on the prime factors of $s$ or $t$.

The calculation is also a direct sufficient criterion without referring to squares. A short interval near any public $B$ can be searched for an integer sharing a sufficiently large part of $F$, if the recovered gcd has a sufficiently large overlap with $P-1$. Equations (1) and (3) show how both requirements can hold at the same integer here.

## 3. Constructed perturbations

The [four examples](perturbed-inputs.csv) have $st=w^2-h^2$ strictly between consecutive squares. The construction selected different signs modulo two large primes in $s$ so that $w$ was not required to be near $s$. Both $s$ and $t$ retained factors greater than $b^2$. The inputs, from 304 to 605 bits, gave the following [successive certificates](perturbed-polynomials.csv).

| Bits | $h^2$ | Recovered $g$ | First norm bits | First bound bits | Second norm bits | Second bound bits |
|---:|---:|---:|---:|---:|---:|---:|
| 304 | 100 | 98691 | 623 | 651 | 2295 | 2417 |
| 404 | 400 | 11798108 | 828 | 872 | 3026 | 3221 |
| 505 | 2116 | 428814667 | 1035 | 1085 | 3791 | 4029 |
| 605 | 9801 | 43703125771 | 1239 | 1302 | 4520 | 4832 |

The recovery received only $N$, used $d=1$, and tried a fixed public scale for the batch. In each case the first polynomial gave $g$, whence the gcd was exactly $u$. All four also satisfied $P+Q=(N+1)\bmod u^2$ with the least nonnegative residue. The second polynomial provides a separate verified route after that same gcd. No enumeration to $g$ or knowledge of $h$ entered either recovery.

At the first attempted radius $2^{\lceil0.06b\rceil+1}$ the 304-bit instance had the correct integer zero but failed the strict norm test. Using $2^{\lfloor0.06b\rfloor}$ on the whole batch gave all eight strict inequalities. The theorem tries dyadic scales, so it requires neither batch setting. The errors themselves in these four examples are small enough to enumerate. The growing-error statement follows from (2)–(4), without a claim about how often such instances occur. See [replay instructions](REPLAY.md).

The first and second recoveries impose different demands. An exact square removes the need to identify $u$ at all once $M$ is known. In the perturbed case a large common gcd that consists mostly of other factors of $N-1$ can still fail the second test. No guarantee of a public list meeting both inequalities for every composite is established.
