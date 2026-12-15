# From one missed level to a whole sequence of prime-power contributions

Research derivation • 14 December 2026

The rounding issue in [note 57](57-all-gaps.md) has a different answer for powers of two. The following computation also gives an all-level extension of the local calculation in [note 09](09-elimination.md). It explains why a single term far above the expected range can change the answer.

## 1. Exactly where recovery is needed

Let $2\le i<j$, $A=2^i$, $B=2^j$ and $N=(A+B+2)/2$. Then $N$ is odd and has $j$ bits. The exceptional family of note 57 is here with $i=2m+1$, $j=i+s-1$, $d=2^{s-1}+1$.

For every $D>1$ dividing $N$ we have $B\equiv-A-2\bmod 2D$. The even residues of $A$ and $B$ are in opposite halves unless both equal $D-1$. Indeed the transformation on even representatives is $r\mapsto2D-2-r$. Thus the sum of the two floor bits is exactly one except at divisors of

$$
 G=\gcd(A+1,B+1)
   =\begin{cases}
     2^g+1& i/g,\ j/g\ \mathrm{both\ odd},\\
     1&\mathrm{otherwise},
    \end{cases}\qquad g=\gcd(i,j).
$$

To see the gcd identity, set $X=2^g$, $u=i/g,v=j/g$. For any common divisor we have $X^u=X^v=-1$ modulo it. If the exponents have opposite parity, raising each equation to the other exponent forces $1=-1$, impossible for a nontrivial odd modulus. If both are odd, Bézout coefficients of $u,v$ sum to an odd integer, so $X=-1$. Conversely $X+1$ divides both in that case. Also $G\mid N$ as $G$ is odd.

For $p^e\parallel N$ put $a=\nu_p(G)$. The deficit after all levels through $e$ is exactly $a$. In particular the answer is yes for $G=1$. For $i$ odd this happens exactly when $j$ is even. Thus in note 57, $s-1$ odd suffices on the dyadic subsequence even if the condition for general even squares fails. For example $s-1=11$ gives $d-2=2047=23\cdot89$ with $89\equiv1\bmod8$.

The full calculation only needs primes of $G$, with all their contributions **above** $e$ kept. This alone gives a polynomial-time test when $g=O(\log b)$ or the factorization of $G$ is otherwise easy. The algebraic exception is consistent with note 09 at reflected offset 2.

## 2. A formula at every level

Take any even positive $X$ and write $X+1=Kp^a$ with $p$ an odd prime, $a\ge1$, $p\nmid K$. For odd $n\ge1$ put $F(U)=\binom U{U/2}$. For block $r=1,\ldots,n$ consider the $a$ levels

$$
            (r-1)a<h\le ra .
$$

**Individual block theorem.** If $p>n$ and $p>\binom n{r-1}K^{r-1}$, then every bit $\lfloor X^n/p^h\rfloor\bmod2$ in that block equals

$$
    \left(\binom{n-1}{r-1}\bmod2\right)\ \mathbin{\mathrm{XOR}}\ (r\bmod2).
$$

**Proof.** Expand $(Kp^a-1)^n$ in the variable $Kp^a$ only for the proof. All terms of degree at least $r$ are divisible by $p^h$. After division their combined parity is $\sum_{k=r}^n\binom nk\bmod2=\binom{n-1}{r-1}\bmod2$ by Pascal's identity. Signs, $K$ and powers of $p$ are odd.

The remaining alternating sum through degree $r-1$ has strictly increasing term magnitudes, since $Kp^a>n$. It has the sign of its last term, negative exactly for odd $r$, and absolute value at most $\binom n{r-1} K^{r-1}p^{(r-1)a}<p^h$. Its floor after division contributes $-1$ or zero. Adding the two parities proves the formula.

**All levels.** Assume the stronger bound

$$
 p>\max\left(\{K,n\}\cup
       \{\binom n k K^k:0\le k<n\}\right).
$$

With $\mathrm{wt}$ denoting binary popcount, the entire valuation is

$$
 \boxed{\displaystyle
 \nu_p(F(X^n))=
 a\left(\frac{n+1}{2}-2^{\mathrm{wt}(n-1)}\right)
       +\left(\left\lfloor\frac{K^n}{p}\right\rfloor\bmod2\right).}
$$

In characteristic two, $(1+t)^{n-1}$ is the product of $1+t^{2^k}$ over the occupied binary positions of $n-1$. Thus the odd coefficients correspond to all binary submasks of $n-1$. All their indices are even. Of the $(n+1)/2$ odd blocks exactly $2^{\mathrm{wt}(n-1)}$ are switched off by the binomial coefficient, and every even block is zero.

For the remaining levels observe that $X^n/p^{na}=(K-p^{-a})^n$ is strictly below $K^n$ by at most $nK^{n-1}/p^a<1$. Since $p\nmid K$, division by any further $p^\ell$ for $\ell\ge1$ gives the same floor as for $K^n$. We have $K^n<p^2$ by the hypothesis. At most one extra bit survives. This last bit is essential.

## 3. A binary criterion for recovering missing levels

The parenthesis in the formula is zero exactly when $n=2^k-1$ for some $k\ge1$. Indeed all even integers through $n-1$ are submasks of $n-1$ exactly when its binary word consists of ones followed by a single zero, also allowing $n-1=0$. Otherwise the first missing even submask is $q=2^{\nu_2(n+1)}<n$. Block $q+1$ therefore contributes all $a$ bits as soon as

$$
                    p>\max(n,\binom nq K^q).
$$

This last sufficient condition uses just one block. For the dyadic pair of section 1, apply it to either $n=u$ or $n=v$ when $p\mid G$. If $p\nmid u+v$, then $e=a$, since $2N=(Kp^a-1)^u+(Kp^a-1)^v+2$ has linear term $(u+v)Kp^a$ and no constant. The entire block then pays the deficit. If $e>a$ one must still check how much of the block is strictly above $e$.

For $u=1,v=3$, $p>3K^2$ suffices for the complete formula at both exponents. Here $e=a$ for every odd $p$ and the two valuations sum to **one bit**

$$
                    \left\lfloor K^3/p\right\rfloor\bmod2.
$$

This prime passes precisely when $a=1$ and that bit is one.

* For $g=7$, $G=129=3\cdot43$, $p=43$ and $K=3$, the bit is zero. The modulus for $(7,21)$ fails at 43.
* For $g=29$, $G=536870913=177\cdot3033169$, $p=3033169$ and $K=177$, the bit is one. The contribution is at $p^4$, after all three lower levels were zero. The other primes 3 and 59 also pass by direct floor counts. The modulus for $(29,87)$ therefore divides the product.
* For $g=11$, $G=2049=3\cdot683$. At $p=683$, $K=3$, changing $v$ from 3 to 5 changes the answer from no to yes. The first active block for 5 is block 3. The prime 3 passes for both pairs.

The arithmetic in section 2 at a specified prime costs polynomial time for these inputs since $n\le b$ and all displayed integers have polynomial bit length. The difficulty in applying it simultaneously to unknown primes of $G$ remains. These are local formulas and do not give the missing universal algorithm.

## 4. Audit

An initial proposed bound used only $nK^{n-1}$ for the first $n$ blocks. It fails at $n=5,K=1,p=7,a=1$. The true bits are $0,0,0,1,0$, while the unqualified formula predicts $0,0,1,0,0$. The two valuations agree by accident. The corrected proof checks each coefficient actually used.

[The arithmetic audit](lucas-blocks.csv) compared 576,489 parameter choices with the full hypothesis, including 384,326 cases with $a>1$. All 2,778,960 level comparisons and all independent factorial valuations passed. The extra bit was one in 61,671 cases. The last two rows have no admissible samples in the tested prime range. Most tests used general even bases. Only 25 parameter choices had a power of two as base.

[The dyadic audit](lucas-dyadic.csv) separately tested 280 genuine instances, through 540 bits, by factoring the small $G$ only. The 720 prime occurrences gave 220 coefficient applications of the all-level formula and 50 applications of the first active block criterion, with overlap allowed. The decisions were 250 yes and 30 no, with 31 total missing prime occurrences counted with multiplicity. Full prime valuations here used factorial quotients. Coverage outside $G$ follows from the elementary residue identity of section 1.
