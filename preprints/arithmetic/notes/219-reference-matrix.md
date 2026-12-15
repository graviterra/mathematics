# Several external primes as a linear map on square relations

Research derivation and finite audit • 15 December 2026

The external references interact. A correction matrix makes their observations linear on the square kernel, up to the choice between complementary factors. The rank then gives a certified lower bound on the number of distinct prime divisors of $N$ before computing the final gcds.

This argument uses [the single-reference proof](218-external-character.md). The matrix has the off-diagonal quadratic symbols familiar from [Rédei theory](https://arxiv.org/abs/1806.06250). We derive an explicit computation on a specified list of norm rows, including the correction when $N$ is a nonsquare at a reference. We make no historical priority claim.

## 1. The observable

Let $R$ list $m$ distinct primes $r\equiv1\bmod8$, all coprime to odd $N$. Put $D=N\prod_{r\in R}r$. Use primitive pairs with $q_i=x_i^2-Dy_i^2$ coprime to $D$. Write $l_r(a)$ for zero on squares and one on nonsquares modulo $r$, on units only. Let $l(a)$ be their vector and $d=l(N)$. Use the quotient
$$
            V=\mathbb F_2^m/\langle d\rangle,\qquad \pi:\mathbb F_2^m\longrightarrow V.
$$
The labels of a divisor and its complement have the same projection. Let $f_i$ be the vector of bits for (1) of note 218, using this common $D$ and all references. No condition $l_r(N)=0$ is imposed. Define
$$
        L_{rs}=l_r(s)\ (s\ne r),\qquad
        L_{rr}=d_r+\sum_{s\ne r}l_r(s).
$$
Thus $L\mathbf1=d$. Fix a primitive root modulo each reference and let $a_r(u)$ be its integer discrete log representative in $[0,r-2]$. With $q_i=(-1)^{e_i}\prod_p p^{e_{ip}}$ set
$$
 \beta_{ir}=
  \frac{2a_r(x_i)-e_i(r-1)/2-\sum_p e_{ip}a_r(p)}{r-1}\pmod2 .           \tag{1}
$$
The norm congruence makes the fraction integral. Only $x_i$ modulo the small references is used. For small references a lookup table suffices. A common pairwise coprime multiplicative basis with exact exponents can replace the primes in this formula. Track multiplicities during gcd refinement, splitting every occurrence of an integer when that integer is refined. Separate out bases that are squares by taking square roots and doubling the exponents until each final base is nonsquare. In (1) square multipliers must be included even though they vanish in the parity step.

The predicted column is $z_i=\pi(f_i+L\beta_i)$. For a dependency $\prod_{i\in J}q_i=T^2$, $T>0$, put $X=\prod_{i\in J}x_i$ and $G=\gcd(X-T,N)$. Then
$$
                    \boxed{\ \sum_{i\in J}z_i=\pi(l(G))\ }.             \tag{2}
$$
A nonzero prediction forces a proper split. One may choose independent predicted directions before computing any numerator modulo $N$.

## 2. Proof of the correction

Use $A,B,c,U,V_0,w$ as in note 218, writing $V_0=B/c$ here. At a reference $r$ put $X/T=(-1)^{\eta_r}\bmod r$. Thus $U\equiv(-1)^{\eta_r}w\bmod r$. The content proof gives $\sum_{i\in J} f_{ir}=l_r(w)$, using only the residue conditions on $r$.

The factor $U+(-1)^{\eta_r}w$ picks out the whole prime powers with sign opposite to that at $r$. From $N$ it selects $N/G$ if $\eta_r=0$ and $G$ otherwise. From the other references it selects exactly those $s$ with $\eta_s\ne\eta_r$. Signs, powers of two and squares all have trivial character at $r$. Hence
$$
       \sum_{i\in J} f_{ir}
        =l_r(G)+(1+\eta_r)d_r+
                         \sum_{s\ne r}l_r(s)(\eta_r+\eta_s).
$$
When $V_0=0$ this follows directly from the common sign. In vector form the right side is $l(G)+d+L\eta$.

Sum the integer fractions in (1) over $J$. The exponents at every prime give twice those of $T$. The number of negative norms is even. A half-turn in the discrete log is the sign $-1$, so
$$
                 \sum_{i\in J}\beta_i
                       =\eta+\left(\tfrac12\sum_{i\in J}e_i\right)\mathbf1.
$$
The last term becomes a multiple of $d$ under $L$. Projection kills it and the previous $d$. This proves (2).

## 3. A rank guarantee and its exact ceiling

Write $M$ for the signed norm parity matrix, $K=\ker M$, and $Z$ for the map with columns $z_i$. In quotient coordinates its observable rank is
$$
    \rho=\operatorname{rank}(Z|_K)
        =\operatorname{rank}\begin{pmatrix}M\\Z\end{pmatrix}
          -\operatorname{rank}(M).
$$
Let $N=\prod_{j=1}^k n_j$ be its unknown whole prime powers. Each gcd selects whole prime powers because $X,T$ are units and $N$ is odd. Every output is a sum of $\pi(l(n_j))$, and all $k$ of these sum to zero. Therefore
$$
              \rho\le \dim\langle\pi(l(n_j)):1\le j\le k\rangle
                   \le k-1.                                            \tag{3}
$$
The middle quantity is the **exact maximum over unrestricted primitive norm rows**. For a whole block product $a\mid N$, put $b=D/a$. Since $\gcd(a,b)=1$ and $D$ is odd, take $x=(a+b)/2$, $y=1$. The norm is $((a-b)/2)^2$ and is coprime to $D$. This row selects $a$ or its complement in $N$. Thus every such projected label is realizable with small bit length. The construction uses the unknown block and supplies an existence proof only.

Select $\rho$ dependencies with independent labels and refine $N$ by their gcds. If this yields $t$ nonempty blocks, each selected gcd is a product of whole blocks. The $t$ projected block labels sum to zero, hence $\rho\le t-1$. **The selected gcds must expose at least $\rho+1$ blocks.** If $\rho=k-1$ they separate all prime powers. One need not know $k$ when selecting the dependencies. Each requested label in the observed image has a preimage computable by one linear solve.

Prime powers of even exponent have label zero. Other coincidences arise from linear dependence among distinct labels. Once the image saturates (3), adding rows cannot raise its rank. Different references or examination of zero-label witnesses can still help.

## 4. Experiments

[Two sets of five references](reference-matrix.csv) were tested on ten composites with three to five distinct prime factors, including powers. Each search used 4,096 continued-fraction steps. We explicitly factored the auxiliary norms in these small tests. Predictions and independent preimages were fixed before the numerator recurrence modulo $N$. The generating factors were used for comparison afterwards.

| Statistic | First set | Second set |
|---|---:|---:|
| Retained rows |31,463|34,392|
| Independent relations checked |7,407|2,855|
| Wrong projected labels with $f$ alone |5,811|2,072|
| Wrong projected labels with (2) |0|0|
| Total rank over ten inputs |21|21|
| Inputs at the maximum in (3) |10|10|
| Fully resolved by independent labels |6|7|

For $N=1,153,243=7\cdot13\cdot19\cdot23\cdot29$ both sets reached rank three. The first selected three gcds giving $13,19,29,161$ as final blocks, exactly the four guaranteed. The second separated all five. For $N=1,101,373=7^3\cdot13^2\cdot19$ both sets could see at most one direction. The two nonzero projected labels agree and $13^2$ has label zero.

During elimination on $Z|_K$, each dependent label supplies an explicit combination in $K\cap\ker Z$. [The supplementary experiment](reference-nullspace.csv) preselected the first eight such combinations per run in addition to the independent predictions. Eleven of these 160 additional gcds were proper. Fully resolved runs increased from 13 to 17 of 20. The common refinement of both reference sets resolved all ten inputs and all 310 distinct queries, counting each input once. A zero label has no guarantee of success.

These experiments use small inputs. The larger controls in [note 218](218-external-character.md) also record empty kernels. The missing step is a polynomially bounded construction from $N$ of rows with sufficient image or other usable splits. The existence proof in section 3 does not supply those rows.
