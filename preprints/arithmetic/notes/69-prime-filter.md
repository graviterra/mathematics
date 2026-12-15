# Squaring the modulus makes the prime contributions linear

Research derivation • 14 December 2026

Here is a deterministic reduction for **all** inputs, with no random character and an efficiently testable condition at a single position. It builds on the residue inversion of [note 64](64-small-grid-inversion.md). Write
$$
 R(M,a,D)=\sum_{\substack{1\le x<M\\ \gcd(x,M)\ {\rm prime}}}
                    \lfloor ax/D\rfloor\bmod2.
$$
Primality here means exactly prime. In particular 1 and nontrivial prime powers with exponent at least two fail the test.

**Theorem.** Factoring odd $N$ of bit length $b$ reduces deterministically to a polynomial-size nonadaptive list of these answers. Only the two moduli $N^2$ and $cN^2$ are needed, where $c$ is a small odd prime coprime to $N$. All numerators are odd and less than $2D$, and the denominators can be taken to be $O(b^6)$. The converse, computing the answers from a supplied factorization, takes polynomial time for these parameters.

Consequently this one sum, if efficiently computed, would suffice for every requested [central-binomial decision](01-signatures.md), without factoring each gcd as a separate subproblem. The known pointwise operations are gcd, primality testing and reading one bit of a short-period sequence. **The sum itself is still missing.** Neither the theorem nor the [finite tests](70-prime-filter-audit.md) give a polynomial running time for that sum. On distinct odd semiprimes the original decision also suffices for this calculation via [note 02](02-linear-reduction.md). The reverse implication from the original decision to arbitrary integer factoring is not used.

## 1. Two observations determine a product and a sum times that product

Choose an odd prime $\ell\nmid cN$. Let $G=(\mathbb Z/\ell)^\times/\{\pm1\}$. Work in its group algebra over $\mathbb F_2$, writing $[a][b]=[ab]$ and $[1]=1$. For each distinct $p\mid N$ put $x_p=[p]$. Define
$$
                     D_0=\prod_{p\mid N}(1+x_p),\qquad
                     H=\sum_{p\mid N}x_p.
$$
The desired object is $H$, the parity histogram of primes up to sign. Its support has size at most $w$, any public upper bound on the number of distinct prime divisors. The product $D_0$ includes every squarefree divisor, potentially many more than $w$.

The observations from note 64 are the signed histograms of the **coefficients on divisibility conditions**. For a weight written as $\sum_{d\mid M} e_d[d\mid x]$, where the brackets on the right denote indicator bits, we get $\sum e_d[d]\in\mathbb F_2[G]$ if the total $\sum e_d$ is zero. That total is the weight evaluated at $x=M$ in the same formula.

At modulus $N^2$ primality of the gcd has indicator
$$
 \sum_{p\mid N}\big([p\mid x]+[p^2\mid x]\big)
                   \prod_{q\mid N,\ q\ne p}(1+[q\mid x]).
$$
Exactly one prime must occur, with valuation one. **Squaring ensures the second level is present for every prime**, regardless of its multiplicity in $N$. In each expanded term, divisibility indicators being multiplied have coprime moduli. Their product thus corresponds to multiplication of their labels. The observed coefficients give
$$
            A=\sum_p(x_p+x_p^2)\prod_{q\ne p}(1+x_q)
                =D_0 H .                                          \tag{1}
$$
The total is zero since $N^2$ is composite.

At modulus $cN^2$ either the previous event occurs and $c\nmid x$, or $c\mid x$ and $\gcd(x,N)=1$. The new total is again zero, and the observation is
$$
             B=(1+[c])A+[c]D_0,\qquad
             D_0=[c]^{-1}\big(B+(1+[c])A\big).                    \tag{2}
$$
This construction works with repeated prime powers. The duplicate signed prime classes that cancel in $H$ are handled later, across distinct auxiliary primes.

## 2. Division with missing frequencies

It would be incorrect to divide (1) directly by $D_0$ in the group algebra. It is always a zero divisor or zero for $N>1$, since its coefficient sum is zero. Write
$$
             |G|=(\ell-1)/2=s m,\qquad s\text{ a power of two},
                  \quad m\text{ odd}.
$$
Use only $m>2w$. Tabulate powers of a generator of $G$ and use each discrete exponent $a$ as the pair $(a\bmod s,a\bmod m)$. All such tables have size polynomial in $\ell$. Let $\zeta$ have exact order $m$ in a field of characteristic two. For $1\le j\le2w$ send a basis element of exponent $a$ to
$$
                        V^a\zeta^{ja},\qquad V^s=1 .
$$
The coefficient ring in $V$ is local since $V^s-1=(V+1)^s$. An element is invertible if and only if evaluation at $V=1$ is nonzero. This also gives an explicit inverse by a finite geometric series after dividing by the value at one.

For $D_0$ this evaluation vanishes exactly when some $\zeta^{ja_p}=1$, where $a_p$ labels $p$. Equivalently,
$$
                        p^{2sj}\equiv1\bmod\ell                    \tag{3}
$$
for some $p\mid N$. Indeed $m\mid ja_p$ means that $[p]^{sj}$ is the identity up to sign. The algorithm tests the value of the **known** element (2), with no individual prime supplied. Discard $\ell$ if any of these $2w$ evaluations vanishes.

For every remaining $\ell$, division gives $H$ at each of the indicated frequencies with all $s$ coordinates retained. At coordinate $v\bmod s$ these are
$$
                   y_j=\sum_{u\in S_v}(\zeta^u)^j,
                   \qquad j=1,\ldots,2w,
$$
where $S_v$ comprises the nonzero histogram entries in that coordinate. Its size is at most $w$. The use of the full $V$ coordinate matters. Merely setting $V=1$ in the numerator would merge different signed labels.

For clarity, the decoding can be proved by elementary linear algebra. If the support size is $h$, the $w$ by $w$ matrix $(y_{i+j+1})_{0\le i,j<w}$ has rank $h$. It is a rectangular Vandermonde matrix times the diagonal of the distinct nonzero roots times its transpose. The leading $h$ by $h$ minor is invertible, including the empty convention when $h=0$. Solve
$$
             \sum_{i=0}^{h-1} e_i y_{i+j+1}=y_{h+j+1},
                         \qquad 0\le j<h.
$$
The unique monic polynomial $Z^h+\sum e_iZ^i$ has precisely the roots $\zeta^u$ in the support, since their product polynomial solves these equations. Enumerate the $m$ candidates and combine the two coordinates by CRT. This recovers the **entire** parity histogram $H$, including entries whose frequencies were never available. The principle is related to [syndrome decoding of BCH codes](https://web.stanford.edu/class/archive/cs/cs250/cs250.1254/lectureNotes/Lecture5-compressed.pdf). No decoding conjecture enters the proof.

One can construct the field without assumptions on $m$. Compute the polynomial of primitive $m$-th roots by starting with $Z^m-1$ and removing by gcd the factors of $Z^{m/q}-1$ for each prime $q\mid m$. All roots are simple. Each irreducible factor has the same degree $f=\operatorname{ord}_m(2)$ by the squaring orbit of a primitive root. While the current squarefree polynomial has more than one such factor, use a gcd to split by a trace bit
$$
                   \sum_{i=0}^{f-1} Z^{j 2^i}
$$
for a monomial of degree $j$ below its degree. Some monomial separates two components. The trace is a nonzero linear functional in each component since its polynomial has degree less than $2^f$ and is nonzero. By CRT an element with different trace bits exists and monomials span the algebra. Powers use repeated squaring or reduction of exponents modulo $m$. Iteration gives a single irreducible factor and the class of $Z$ has exact order $m$. All steps are polynomial in $\ell$.

## 3. A public batch guaranteeing enough good primes

Take $w$ maximal with $\prod_{j=1}^w(2j+1)\le N$. Ordering the odd primes shows that $w$ suffices. Since at least the last half of the factors are at least $w$, we have $w=O(b/\log(b+2))$. Choose the first odd prime $c$ coprime to $N$. The primorial bound below gives $c=O(b)$.

Double a bound $X$ from 8. At each stage put $S=8\lceil\log_2 X\rceil$. List odd primes $\ell\le X$ satisfying
$$
                  \ell\nmid cN,\qquad s\le S,\qquad m>2w .
$$
Stop and use that stage's list when its product exceeds $2^J$, where
$$
 J=4S b w(2w+1)+b w(w-1)+2b+w+1.
$$
The list depends on no answers.

For a fixed power of two $s$, all primes failing a frequency test divide the nonzero integer
$$
                    \prod_{p\mid N}\prod_{j=1}^{2w}(p^{2sj}-1).
$$
Its log to base two is less than $2s b w(2w+1)$. Summing over powers of two up to $S$ gives the first term of $J$. A collision up to sign between distinct primes $p,q$ requires $\ell\mid p^2-q^2$. Their combined loss in log product is bounded by $b w(w-1)$ as in [note 65](65-small-grid-factoring.md). Neither product needs to be built.

Among the frequency survivors retain the histograms of greatest support size. That size is the number of distinct prime divisors, since an uncollided prime modulus exists by the loss budget. Each collision strictly drops the size. For the retained moduli compute the reductions of
$$
                       \prod_{p\mid N}(Y-p^2).
$$
The sum of absolute coefficients is $\prod(1+p^2)\le2^wN^2$. The remaining product exceeds twice this bound. Signed Chinese remaindering and the integer root decoder of note 65 therefore give all distinct primes. Divide them out to recover every exponent.

**Size of the list.** The product of all primes up to $X$ has log to base two at least $X-O(\sqrt X\log X)$, by the central binomial and lcm argument of note 65. If $s>S$ then $\ell-1$ is divisible by twice the first power of two greater than $S$, so at most $X/(2S)$ integers in the range starting at 2 can qualify. This costs at most $X/16$ bits. For $s\le S$ and $m\le2w$, one has $\ell\le4Sw+1$, so the cost is at most $(4Sw+1)\log_2 X$ bits. Discarding 2 and divisors of $cN$ loses $O(b+\log c)$ further bits. These elementary estimates also justify the bound on $c$ by considering only the first exclusions.

Consequently a sufficiently large constant times $b^3/\log_2(b+2)$ suffices for $X$, allowing the next doubling. Indeed $J=O(b^3/\log b)$ there and the constant in the leading loss can be dominated by increasing that constant since $S=O(\log b)$. For bounded $b$ termination follows by letting $X$ grow with $J=O(\log X)$.

The parameter called $s$ in note 64 is $2s$ in the present notation. Its denominator is therefore less than $64s\ell^2$, giving $D=O(b^6)$ with room to spare. Both moduli have $O(b)$ bits. The two full grids at each chosen $\ell$ can be fixed before a single answer. One can also compute the smaller public certificates of [note 66](66-small-grid-audit.md) before asking.

## 4. Polynomial converse and exact scope

From known factors one can compute both sets of answers for the chosen parameters even though $D_0$ may have exponentially many terms before collection. Repeat equations (1) and (2) over the unit group modulo $4D$ **without** identifying opposite labels, retaining every residue. The divisibility expansions leading to those formulas hold there too. The group contains every required prime label since $\gcd(cN,4D)=1$. Use cyclic group operations or ordinary multiplication tables and binary coefficient addition. For each retained residue $d$ dot the resulting vector with the row
$$
        \sum_{0\le j<[M d^{-1}]_{4D}}\lfloor a d j/D\rfloor\bmod2
$$
at the appropriate modulus $M$. This is the periodicity calculation of note 66. Thus the exponential squarefree expansion is avoidable in both directions once the relevant starting information is present.

This gives an equivalence with factoring for the **specified small grids on these constructed moduli**, with a single deterministic filter instead of the randomized character choice in note 65. It does not equate factoring with a single yes/no answer. Additional background on the equality between local membership and a global sum is in [note 05](05-origins.md). Testing a gcd for primality is individually polynomial by [Agrawal, Kayal and Saxena](https://doi.org/10.4007/annals.2004.160.781). Direct enumeration of $x$ in the definition is still exponential in $b$.
