# Repeated primes, rank loss and the graph of a rational functional

Research derivation • 14 December 2026

Keep the **ordinary pair of losses** and the exact integer deficit of [note 132](132-deficit-gram.md) on powers of the modulus. For a general odd $N$ the same mixed difference gives a symmetric form that can have both signs. Here is an exact criterion for which hidden valuation sequences survive, together with a way to extract an exponent from a space containing even one such sequence. The criterion is sufficient for the reduction and has no universal guarantee here.

## 1. What survives the reversal

Use $e_p=\nu_p(N)$, $w=\sum e_p$, $v_p(i)=\nu_p(C_i)$ and $1\le i\le J$. With $K_a$ as in note 132 let $K=\sum_{a=1}^{2J}K_a$. Define a $J\times w$ hidden matrix
$$
    H_{i,(p,r)}=\#\{\ell\ge0:r+\ell e_p\le v_p(i)\},
                   \qquad 1\le r\le e_p.
$$
Let $R$ reverse the $e_p$ coordinates within each prime block. Let $\mathbf 1_p$ be its block indicator in $\mathbb Q^w$, and $\mathbf 1=\sum_p\mathbf 1_p$. The diagonal counting identity of note 132 gives
$$
    K=HRH^\top,\qquad v_p=H\mathbf 1_p,\qquad
    T_i=Jw-D_{N^J}(i,1)=\sum_p v_p(i).
$$
Indeed $t+u\equiv1\bmod e_p$ means that the two residues in $1,\ldots,e_p$ sum to $e_p+1$. All such pairs are counted once. The public rational space
$$
                  \mathcal E=\operatorname{col} K+\mathbb Q T
$$
therefore has dimension at most $w$. Here public means computable from the specified oracle replies. If $K$ has rank $w$ all $v_p$ belong to this space.

There is a finer statement. For $W=\operatorname{row}H\subseteq\mathbb Q^w$, identify rows with column vectors. Since $\ker H=W^\perp$, membership of $v_p$ in $\mathcal E$ is equivalent to
$$
     \mathbf 1_p\in RW+W^\perp+\mathbb Q\mathbf 1.
$$
Taking orthogonal complements and using $R^\top=R=R^{-1}$, this is equivalent to
$$
        \sum_{r=1}^{e_p}u_{p,r}=0
        \quad\text{for every }u\in W\cap R W^\perp\cap\mathbf 1^\perp.     \tag{1}
$$
In particular a dependency internal to a block need cause no loss. A genuine failure for one prime requires a direction with a nonzero sum in that block and an opposing sum elsewhere. This is an exact criterion for this chosen space. It is not a necessary condition for every recovery procedure.

## 2. An alternative test before specializing the weights

Retain the exponent of each diagonal in the generating matrix
$$
  K(z)=\sum_{a=1}^{2J}K_a z^{a-1}=H(z)R H(z)^\top,\qquad
  H(z)_{i,(p,r)}=\sum_{\ell\ge0}[r+\ell e_p\le v_p(i)]z^\ell .
$$
This follows because $t=r+\ell e_p$ and $u=e_p+1-r+\ell' e_p$ give $a-1=\ell+\ell'$. If $K(z)$ has rank $w$ over $\mathbb Q(z)$ its column space equals that of $H(z)$. This condition is testable, for example by checking ranks at $2Jw+1$ distinct small integers. A nonzero minor of order $w$ has degree at most $2Jw$.

Even if evaluation at one drops rank, the following computes a space containing $\operatorname{col} H(1)$. Take a matrix $A(z)$ of independent columns of $K(z)$ over $\mathbb Q(z)$ spanning its column space. Among its nonzero maximal row minors select one of least order of vanishing at one. Such a basis can be found in polynomial time. Start with any nonsingular row basis. Whenever replacing a row by an outside row reduces the order, make that replacement. Each improvement decreases a nonnegative integer bounded by $2Jw$. With no improvement, every entry of $U(z)=A(z)A_I(z)^{-1}$ is regular at one by the row replacement determinant formula. This also proves minimality, since every other maximal minor divided by the chosen one is a minor of $U(z)$. The rows indexed by $I$ are the identity.

Every polynomial column $h(z)$ in that rational space satisfies $h(z)=U(z)h_I(z)$. Specialize at one. Under the rank condition all $H(1)$ columns are in $\operatorname{col}U(1)$. The same conclusion holds if the two generic ranks agree at a smaller value, although that equality may require hidden information to certify. Polynomial degrees and coefficient bit sizes are bounded by polynomial-size determinants. Keeping weights can rescue a specialization. It cannot split two identical columns of $H(z)$.

## 3. How a rational space yields an exponent without identifying the prime

The following lemma applies to either space above and to any other supplied rational space of polynomial description. Suppose $N$ has $b$ bits and $\mathcal E\subseteq\mathbb Q^J$ has dimension $1\le d\le b$. Set
$$
       r=d+1,\quad B=4rN(J+2),\quad L=2^r B,\qquad
                        2^J>(rL)^{r+1}.                           \tag{2}
$$
One can choose $J$ in advance with $r=b+1$ or any known upper bound. Doubling until (2) holds takes $J=O(b^2+b\log b)$ for such bounds. There is a deterministic polynomial-time computation of an integer $E>0$ divisible by $p-1$ for **every** prime whose sequence $v_p$ lies in $\mathcal E$.

Choose $d$ pivot positions $I$ giving a coordinate isomorphism on $\mathcal E$. Compute $U$ with identity rows there so every $v\in\mathcal E$ equals $Uv_I$. Round each entry of $\sum_{i=1}^J 2^{J-i}U_{i,:}$ to the nearest integer, forming the row $a$. Construct the rank-$r$ lattice
$$
             (c,n,a c-2^J n),\quad c\in\mathbb Z^d,\ n\in\mathbb Z.
$$
If $v_p$ is present, take $c=(p-1)(v_p)_I$ and $n=1$. Each coordinate of $c$ has absolute value at most $NJ$. The last coordinate is bounded by $dNJ/2+N(J+2)$ from rounding and the exact dyadic tail in note 132. The whole vector has norm at most $B$.

Use [LLL reduction with parameter 3/4](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) and retain every reduced row of norm at most $L$. Their rational span contains every vector of norm at most $B$. Indeed, if its last nonzero integer coefficient is at row $k$, the $k$th Gram–Schmidt vector has norm at most $B$ by orthogonal projection. The Lovász and size reduction inequalities give squared Gram–Schmidt norms at most $2^{k-j}B^2$ for $j\le k$. Summing the bounds for an ordinary row using coefficients of magnitude at most one for its earlier orthogonal components gives norm at most $2^{r/2}B$.

The projection to $c$ on this short span is injective. Otherwise a minimally dependent subset of projected rows has an integral relation given by signed cofactors of a full-rank column restriction, with each coefficient bounded by $(rL)^r$. For a zero row use coefficient one. The same relation of the original independent lattice rows yields a nonzero vector $(0,n,-2^Jn)$ with integer $n\ne0$. Its last coordinate has magnitude at least $2^J$ and at most $rL(rL)^r$, contradicting (2).

Solve the linear equations $F(c)=n$ on the retained rows, extending the rational linear functional to all of $\mathbb Q^d$ with any free coefficients zero. The desired short vectors force
$$
                          F((v_p)_I)=1/(p-1).
$$
Because $(v_p)_I$ is integral, the least common multiple of denominators of $F$ works as $E$. Empty short spans may be assigned $E=1$. All operations have polynomial bit complexity. No search over possible coefficient vectors is involved.

For an odd residual with at least two distinct primes a multiple of even one such $p-1$ suffices for a randomized split. If $q-1\nmid E$ for another prime, at most half the units modulo $q$ satisfy $x^E=1$. Otherwise use the independent levels of note 132. Reduction of uniform units modulo prime powers to the distinct prime fields preserves uniformity and independence. A gcd revealing different behavior at two primes is proper even with multiplicity. A nonzero nonunit already splits the residual. Recursion needs the condition anew at every node where an exponent is needed. Prime powers can be detected directly by exact roots. A failed rank certificate does not certify impossibility.

## 4. A deterministic special case with no rank test

The total $T$ alone gives $A=\sum_{p\mid N}1/(p-1)$ by dyadic summation and rational reconstruction. Its denominator is at most $N$, and the tail after $J$ terms is at most $w(J+2)2^{-J}$. Choose it below $1/(2N^2)$. If there are two distinct primes and $A=a/c$, then
$$
    q=\frac{(a+c)(p-1)-c}{a(p-1)-c}.
$$
Try all $1\le e,f\le b$ and find the integer roots of
$$
       X^e((a+c)(X-1)-c)^f-N(a(X-1)-c)^f.
$$
This is nonzero by degree. For the true exponents $N=p^e q^f$ it has root $p$. Use polynomial factorization over the rationals as in the linked LLL paper and verify by division. This gives deterministic recovery under the two-prime promise, for arbitrary multiplicities, with the exact deficit oracle.

## 5. Checks

The [rank census](mixed-span.csv) covers all 4,663 odd inputs below 50,000 with at least two distinct primes and a repeated prime. At $J=b$, 172 lacked full column rank in $H$. All retained every $v_p$ after adjoining $T$. At $2b$ all had full rank. On $3^e\cdot5$ for $2\le e\le40$ there were still two deficient cases at $4b$. Every tested space retained the target vectors. These short scans check only membership.

The [graph experiment](mixed-graph.csv) used the longer bound (2) on nine products up to 140 bits. A public principal submatrix of $K$ at the first $2b$ indices provided column choices. The oracle simulator supplied the resulting columns and $T$ from known factors. All nine spaces had dimension $w$. In all nine the lattice calculation gave exactly the least common multiple of $p-1$ and base two gave a verified proper divisor. The lemma guarantees divisibility and allows larger outputs. These finite examples do not prove that (1) always holds.
