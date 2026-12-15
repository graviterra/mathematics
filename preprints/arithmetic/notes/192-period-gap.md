# A period gap that would suffice even with arbitrarily coarse polynomial resolution

Research derivation • 14 December 2026

There is a way to avoid finding a return time, a multiple of it, or the value of a residue at any named factor. We can construct tests for which **one of two widely separated ranges is guaranteed**, on every residual input. Under the prime supply in [note 191](191-cyclotomic-growth.md), even a coarse choice of range would suffice for deterministic factorization. The choice itself remains open.

## 1. The comparison

Let $N=\prod_{i=1}^t p_i^{e_i}$ be an odd composite of bit length $b$ after preliminary small divisions. Fix any positive constant integer $A$. We construct cyclic quotient actions of prime order $\ell>b^{A+2}$ from at most three small prime conductors. For such a character $\chi:(\mathbb Z/f)^\times\to\mathbb F_\ell$ in additive notation, define one bit
$$
                B_N(\chi)=[\,\exists p\mid N\ \text{prime with }\chi(p)=0\,] .
$$
The distinct primes dividing the squarefree conductor $f$ are coprime to $N$. We charge polynomial cost for their values. The zero character can be answered directly.

Here is an explicit group interpretation. In $(\mathbb Z/N)[X]/\Phi_f(X)$ write
$$
             \theta_j=\sum_{\chi(a)=j}X^a,\qquad j\in\mathbb F_\ell
$$
where $a$ ranges over unit residues. For every $j$ and $0\le c<\ell-1$ include $\theta_j+c$ in a tuple. Define $D_p$ as the least positive $D$ such that $x^{D+1}=x$ for every tuple entry modulo $p$. This is the joint multiplicative period on nonzero components, with zeros imposing no condition.

* If $\chi(p)=0$, the $p$th power fixes all entries. Thus $D_p\mid p-1$.
* Otherwise it shifts the periods by a nonzero step. They are distinct as algebra elements. Indeed the primitive powers of $X$ are a basis for squarefree $f$ over fields of characteristic coprime to $f$, by the tensor product of the prime-conductor bases and CRT on indices. Some field component has an entry moved by Frobenius, so its degree over the prime field is exactly $\ell$. In that component the $2^{\ell-1}$ subset products of its translates are distinct. The translates are nonzero and have distinct shifts since $p>\ell$. The corresponding distinct monic polynomials have degrees below $\ell$, so they cannot agree there. This gives $D_p\ge 2^{\ell-1}$.

Consequently, for $D_*=\min_{p\mid N}D_p$,
$$
 B_N(\chi)=1\ \Longrightarrow\ \log_2 D_*< b,\qquad
 B_N(\chi)=0\ \Longrightarrow\ \log_2 D_*\ge\ell-1 .
$$
A polynomially large gap in **the bit length of the period** is possible, with the polynomial chosen before the construction. This is a minimum over unknown prime components. The period modulo the whole input is generally a common multiple and does not answer the question. A supplied factorization evaluates the comparison simply by the character labels. We have not produced an efficient public evaluator for the bit.

## 2. Making every hidden row visible somewhere

Fix $\ell$ as above with $\ell>8b^2$. For primes $r=1\bmod\ell$ not dividing $N$, let $a_r$ denote a discrete log in the order-$\ell$ quotient. Use a generator table at the small prime $r$. Form the unknown row vectors
$$
               v_i=(a_r(p_i))_r,\qquad V=(a_r(N))_r=\sum_i e_i v_i .
$$
Only $V$ is directly observable. Each query supported at up to three coordinates asks whether some row is perpendicular to the query.

Use all such $r$ through $Z=(100(b+\ell+2))^{40}$, and include any desired additional polynomial-size data coordinate. Assume $\ell$ is coprime to $N$ after trial division. For every nonzero $u\in\mathbb F_\ell^t$, at most $2/\ell$ of the total log weight of the original coordinates has $\sum_i u_i a_r(p_i)=0$. To prove this take representatives $0\le u_i<\ell$, set $C=\prod_i p_i^{u_i}$, and work over $\mathbb Q(\zeta_\ell)$. At some $p_i$ the valuation of $C$ is prime to $\ell$, forcing extension degree $\ell$ on adjoining $C^{1/\ell}$ by the ramification index. This field is Galois over the rationals. Its split primes give exactly the zero coordinates for this combination. The two splitting estimates in note 191 have main terms in ratio $1/\ell$. Their degrees are at most $\ell^2$, and $\log C\le b\ell$ gives the same polynomial discriminant estimate. With the indicated $Z$ the error and omitted primes cost less than one quarter of each main term. This bound is uniform for every $u$. No enumeration of the $u$ is needed.

In particular the rows are linearly independent. Also there is a coordinate $u$ where every row is nonzero, by a union bound over at most $b$ rows. Find one by the single-coordinate queries. Normalize each row by that coordinate, writing $w_i=v_i/v_{iu}$. For this choice of $u$, each pair of normalized rows agrees in at most $2/\ell$ of the log weight, by the bound applied to the corresponding two-term combination. A second union bound gives a coordinate $v$ with all $w_{iv}$ distinct.

## 3. Recovering the scales

For any coordinate $r$ try all $\lambda$ in the query $a_r-\lambda a_u$. The yes answers give exactly the set of ratios $w_{ir}$. The largest cardinality is $t$, so it identifies both the row count and a separating coordinate $v$. Label the rows by $\alpha=w_{iv}$. To assign a candidate $\mu$ from the list for $r$ to that row, test
$$
        a_r+j a_v-(\mu+j\alpha)a_u,\qquad j=1,\ldots,t .
$$
The true assignment gives all yes. For a wrong assignment the row labeled $\alpha$ never gives zero, and each other row can give zero for just one $j$. Thus it fails at least one test.

Now solve the observable linear system $V=\sum_i c_i w_i$. Row independence gives a unique solution. It has $c_i=e_i v_{iu}$, so $c_i w_i$ is the entire actual label vector of $P_i=p_i^{e_i}$. This is where the public product contributes. No separate measurement of a scalar or identification of the multiplicities is necessary. All character queries have at most three terms. They can be asked nonadaptively by enumerating all supports and coefficients within the polynomial bounds.

## 4. Getting enough small fields

One may try primes in increasing polynomial ranges until the following explicit data are available. Take $L=100(b+2)^{A+3}$, $X=(100L)^{20}$ and all primes $\ell\in[L,2L]$. Use distinct primes $r\le X$ with $\ell\mid r-1$ for one such $\ell$, assigning each $r$ once. Denote $h_r=(r-1)/\ell$ and $D=b\lceil X/L\rceil$. The log weight of the selected $r$ is $\gg X/\log L$. Indeed at each $\ell$ the splitting estimate of note 191 for $\mathbb Q(\zeta_\ell)$ gives at least $X/(2(\ell-1))$ for sufficiently large $b$. There are $\gg L/\log L$ such $\ell$ by the prime number theorem. Each $r$ is counted at most $\log X/\log L$ times. All small divisions and finite exceptional lengths may be handled directly. These bounds are for the proof and are very expensive.

At each $r$ the reconstructed labels determine the multiset $P_i^{h_r}\bmod r$ by the definition of the quotient. Use the monic polynomial
$$
       F_r(Y)=Y^{D-th_r}\prod_{i=1}^t(Y^{h_r}-[P_i^{h_r}]_r)\pmod r .
$$
Combine coefficients by CRT at $M=\prod r$. Every $P_i$ is a root modulo $M$, without any cross-field row matching. For large $b$,
$$
             \frac{\log_2 M}{D}\gg \frac{L}{b\log L}> b+4.
$$
With radius $2^b$, [note 30, section 2](30-mixed-residues.md) gives a polynomial-time integer list containing every $P_i$. Check prime powers by integer roots and primality tests, and verify divisibility and multiplicity. This proves the reduction for arbitrary composites. It also shows why no fixed list of safe primes or heuristic distribution of primes in a thin progression is required.

## 5. A finite decoding test with a separate bit supplier

[The table](kernel-decoder.csv) uses four products of three to eight distinct primes with multiplicities, followed by the five ordinary controls of [note 183](183-width-tests.md). An oracle with the known reference primes returned only the yes or no in section 1. The decoder used $N$ and those binary answers. **All nine factorizations used supplied answers.** No claim of public factorization of the 514, 640 or 1,024 bit ordinary controls follows from this test.

The small trials use early rank checks and $r=2\ell+1$ prime, allowing direct CRT on the polynomial with roots $P_i^2$. We used 534 such fields and 1,719,949 bit queries. At the 1,024-bit product there were 157 fields and 817,561 bit queries. All final block lists matched the reference independently. This tests reconstruction and its scaling step, leaving the period comparison itself unevaluated. See also [the external control experiment](193-external-reference.md).

## 6. A direct check of the local versus global distinction

For a [separate small test](gap-periods.csv) take $r=47,\ell=23$ and the quotient by the two signs. Use the actual tuple of translates of $X+X^{-1}$ modulo $\Phi_{47}$, with joint periods calculated by modular powering at known reference primes. All other conjugates give the same joint period because the tests are invariant under the corresponding algebra automorphisms. These tiny examples use $\ell-1>b$, enough to separate the ranges in the experiment, with no claim of satisfying the full asymptotic batch bounds.

At $8149=29\cdot281$, the period at 281 is 280. At 29 it has 112 bits. The global period has 116 bits. A detector comparing only the global period with the input would return the wrong answer here and in all four mixed examples. This is why replacing the minimum with the global order invalidates the reduction.
