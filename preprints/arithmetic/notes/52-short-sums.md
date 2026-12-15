# Why a short progression of Salié terms loses the needed correlation

## 1. The attempted shortcut

One possible implementation of [note 49](49-loudness.md) would compute just a short block of summands, rescale their sum and use a new threshold. This fails on sufficiently large versions of the same polynomial-size grid family, even with arbitrary weights and a different progression and threshold on every grid. The proof does not require a randomness model for the omitted terms.

Use the parametrization $S_N(a^2/4,1)$ of note 49. For each auxiliary prime $p$, put $a=j/p\bmod N$ and keep terms at
$$
                      x=x_0+d h\bmod N,\quad 0\le h<H .
$$
Zero weights are allowed, and the progression may wrap. The start, step, complex coefficients and real threshold can depend arbitrarily on $N,p$ but are fixed across $j$ on that grid. A summand's reciprocal phase and Jacobi symbol can be absorbed into its coefficient. After taking magnitude the start phase cancels. Thus these rules include all outputs of the form
$$
      g_{pj}=\operatorname{sgn}\bigl(\bigl|P_p(e(u_p j^2/N))\bigr|^2-c_p\bigr),
                \qquad \deg P_p<H,                         \tag{1}
$$
where $u_p=d/(4p^2)\bmod N$. Choose a fixed convention at equality for each grid.

**Theorem.** Fix any polynomial bound $H=H(b)\ge1$. There are polynomial bounds for trial division and the size of the auxiliary primes, specified below, for which every remaining odd composite with two or more distinct primes satisfies
$$
                       |\mathbb E_{\mathcal D}g F|\le1/64.     \tag{2}
$$
This contradicts the sufficient correlation $\sqrt{s}/16$ of note 49 and therefore rules out the specified comparison guarantee in that model. In particular a single rule of this form cannot answer all inputs with that guarantee across all grids. The grid size here is allowed to grow with the proposed window bound. This is not a lower bound against all polynomial-time algorithms, or even against arbitrary choices of nonconsecutive terms. It concerns the specified square parametrization.

## 2. Large quadratic sums need a restricted linear coefficient

Use $\|x\|$ for distance to the nearest integer. Let $0<\eta<1$ have integer reciprocal, $C=4/\eta^2$, $D=4C$, $B=32C^4$, $J=(D+8B)/\eta$. For $p\ge8C^2$, if
$$
       \left|p^{-1}\sum_{j=0}^{p-1} e(\alpha j^2+\beta j)\right|\ge\eta ,
$$
then for some $1\le d\le D$ one has
$$
                            \|d\beta\|\le J/p.                \tag{3}
$$
The conclusion is uniform even over **arbitrary real** $\alpha$.

To prove it, square the sum and group by the difference $h$ of two indices. The geometric sum bound gives
$$
     \eta^2p^2\le p+2\sum_{h=1}^{p-1}\min(p,1/(2\|2\alpha h\|)).
$$
When the denominator vanishes the minimum is $p$. At least $p/C$ indices have $\|2\alpha h\|\le C/p$, since the other indices contribute at most $p^2/C$ after the factor two, and $p\le p^2/C$. Two consecutive good indices have positive gap $q\le2C$. Write $2q\alpha=m+\gamma$ with $m$ integral and $|\gamma|\le2C/p$.

Every good index also satisfies $\|\gamma h\|\le q C/p$. If $\gamma\ne0$ their number is at most
$$
                   (2C+3)\left(1+\frac{2qC}{p|\gamma|}\right).
$$
Indeed the real values $\gamma h$ span an interval of length at most $2C$, and the indices within $qC/p$ of any particular integer form an interval of the indicated length up to an endpoint. Since $p\ge2C(2C+3)$, comparison with $p/C$ gives $|\gamma|\le4q C^2(2C+3)/p^2\le B/p^2$. This bound also holds for $\gamma=0$.

Set $d=2q$. The phase now has quadratic coefficient $m/d+\gamma/d$. On each residue class modulo $d$ the rational quadratic part is constant. Along that progression the remaining quadratic factor has total variation at most $2\pi B/d$ by integrating its derivative over $[0,p]$. Partial summation against $e(\beta j)$ bounds the total magnitude over all residue classes by
$$
                       \frac{d+2\pi B}{2\|d\beta\|}.
$$
If the denominator is zero (3) already holds. Otherwise the assumed magnitude proves (3).

## 3. Why few primes can satisfy this condition

For a nonconstant frequency $k$ of $F$ in $[1,N)$, its additive order $N/\gcd(k,N)$ is at least the smallest prime factor. Use trial division through $D$ to make this greater than $D$. On each auxiliary prime grid let $\beta_p=(t+k/N)/p$ with $0\le t<p$, $p\mid k+tN$ as in note 49. If (3) holds, there is an integer $v$ with
$$
            |v|\le J+D,\qquad p\mid d k+vN
$$
by taking $v=dt-p\operatorname{round}(d\beta_p)$. None of the integers $dk+vN$ is zero by the order bound. Thus large correlations are confined to primes dividing an explicit **bounded number** of integers, for each hidden $k$. No such integer has to be constructed.

In the weights $w_p$ of note 49, the total weight of exceptional primes is bounded by
$$
 W_* = 8C^2\lceil\log_2(8C^2)\rceil+
    D(2J+2D+1)(b+\lceil\log_2(J+2D+1)\rceil).
$$
The first term covers small primes. The second counts the logarithms of all the possible nonzero integers in absolute value. Take $X$ large enough that $W\ge W_*/\eta$, in addition to the conditions of note 49, and handle divisors up through $X$. All bounds are polynomial in $b$ and $1/\eta$. It follows that
$$
    \sum_{p\le X}\frac{w_p}{W}
    \sup_{\alpha\in\mathbb R}
      \left|p^{-1}\sum_{j=0}^{p-1}e(\alpha j^2+\beta_p j)\right|
                                      \le 2\eta .             \tag{4}
$$
The supremum is **inside** the average. Only the linear term is fixed by the frequency being tested. The dyadic cutoffs chosen in note 49 can always be enlarged to meet this condition.

## 4. From a tuned threshold to bounded Fourier mass

As a function of an angle $x$, the quantity $|P_p(e(x))|^2-c_p$ is a real trigonometric polynomial of degree at most $H-1$. Unless identically zero it has at most $2(H-1)$ zeros on a period, by clearing negative powers and counting polynomial roots. Its signed threshold on the $N$-point circle has cyclic total variation at most $8H$, allowing isolated ties. A constant answer has variation zero. The normalized discrete Fourier coefficient at $0<|r|\le N/2$ has magnitude at most
$$
              \frac{8H}{N|1-e(r/N)|}\le \frac{2H}{|r|},
$$
by taking the first difference. The Fourier norm is therefore at most $A=1+4H(1+b)$. Substitution of $x=u_p j^2/N$ expresses (1) as a sum of quadratic phases with total absolute coefficient at most $A$. The same conclusion holds for any other such bounded-mass quadratic expansion, even with unrelated coefficients on each grid.

For each nonconstant $k$ of $F$, (4) gives $|\mathbb E_{\mathcal D} g(a)e(ka/N)|\le2A\eta$. Take $\eta=1/(256 A R)$ with $R=4b$ from note 49. The actual answers can depend on $(p,j)$. By the Fourier norm of $F$ and its small mean,
$$
          |\mathbb E_{\mathcal D}gF|
             \le1/4096+2AR\eta<1/64.
$$
This proves (2). The proof uses an upper bound on variation of the threshold as a function of its **single circular argument**. A nonlinear interaction among several unrelated phases need not have this bound.

## 5. Finite trials with favorable thresholds

[The window table](salie-windows.csv) uses three inputs with two, three and four distinct prime factors. At each of nine scales it takes five small primes and compares the first 8, 32 or 128 positions of the sum. Nonunit positions contribute zero. The threshold and the sign convention are selected **with the true labels available** to maximize absolute correlation on each grid. The reported values are average correlations across the five primes. They are empirical and use equal weights within each row, unlike the guarantee in section 3.

| Modulus | Full sign, scale 13 | Best of the three short windows, scale 5 | Best of the three short windows, scale 13 |
|---|---:|---:|---:|
| 900720143 | 0.967814 | 0.391088 | 0.023530 |
| 1041537223 | 1.204449 | 0.466427 | 0.029246 |
| 62686991 | 1.362546 | 0.385201 | 0.064670 |

The statistic is the signed product with the **logarithm**, so it can exceed one. It is not a probability or a normalized Pearson correlation. There were 247,839 grid positions with all three lengths evaluated at each position. The best threshold was computed by sorting the squared magnitudes, grouping ties after numerical rounding, and testing every distinct cutoff. An independent replay used local characters and direct threshold updates. All ordering digests and rounded statistics agreed. The finite sizes do not approach the conservative asymptotic bounds of the proof.

The tests do not exclude alternative representations of the Salié sum, exact transforms that use its full support implicitly, or predictors that exploit the modulus by other means.
