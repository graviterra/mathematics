# A sharp odd denominator for products near a central binomial

Research derivation • 14 December 2026

Write $F(n)=\binom{2n}n$, so that the original coefficient is $C_k=F(2^{k-1})$. Take $\ell,r\ge0$, $m=\ell+r\ge1$ and $n\ge\ell$. Form only $m$ nearby factors,
$$
 P_{\ell,r}(n)=
   \prod_{j=1}^{\ell}(2n-2j+1)
   \prod_{j=1}^{r}(n+j),\qquad E_m=(2m-1)!! .
$$
Write $P_{\rm odd}$ for the odd part of this product.

**Theorem.** For every choice of the split $(\ell,r)$ the least positive odd integer $E$ such that
$$
                    P_{\rm odd}\mid E F(n)
         \quad\text{for every }n\ge\ell
$$
is $E_m$. More strongly every admissible $E$ is divisible by $E_m$. Consequently
$$
       \boxed{\displaystyle
          B_{\ell,r}(n)=\frac{P_{\rm odd}}{\gcd(P_{\rm odd},E_m)}
                               \ \mid\ F(n).}                         \tag{1}
$$

The sharpness statement concerns all central binomials with fixed $\ell,r$. It is **not** asserted for the dyadic subsequence. Formula (1) itself holds without restrictions on $n$ beyond those stated.

## 1. Super Catalan factorization

The classical super Catalan numbers are
$$
 S(z,m)=\frac{(2z)!(2m)!}{z!\,m!\,(z+m)!}.
$$
See [Gessel and Xin, *A Combinatorial Interpretation of the Numbers 6(2n)!/n!(n+2)!*](https://cs.uwaterloo.ca/journals/JIS/VOL8/Gessel/xin.pdf) for background on this family. The proof here only needs an elementary integrality argument. At any prime-power level $D$, put $a=[z]_D$, $b=[m]_D$. The factorial floor difference for $S$ is
$$
             [2a\ge D]+[2b\ge D]-[a+b\ge D]\in\{0,1\}.
$$
This follows by cancellation of the integer parts. If both are below half there is no carry. If both are at least half there is a carry. Thus the factorial quotient is integral.

Cancel the even factors in the descending window. This gives
$$
 P_{\ell,r}(n)=
 \frac{(2n)!(n-\ell)!(n+r)!}{2^\ell(2n-2\ell)!(n!)^2},\qquad
            2^r E_m F(n)=P_{\ell,r}(n) S(n-\ell,m).                \tag{2}
$$
Taking odd parts proves sufficiency and (1). In particular all multiplicities left over after the correction are certified.

## 2. Why the correction is sharp

For each odd prime $p\mid E_m$ choose any power $q=p^e>m$ and put $n=q-r$. Then $z=n-\ell=q-m$. For every $D=p^i\le q$ the residues of $z$ and $m$ are either both zero or sum to $D$. In the second case precisely one is above half since $D$ is odd. The floor difference above is zero. At all larger levels $D\ge3q$, both arguments and their sum are below half. Thus $p\nmid S(q-m,m)$.

Taking the $p$-valuation in (2) now gives
$$
       \nu_p(P_{\rm odd})-\nu_p(F(n))=\nu_p(E_m).
$$
This forces every odd prime power in the proposed correction, separately for each split. The witnesses can use a different $n$ for each prime. In the degenerate case $E_m=1$ there is nothing to force.

## 3. A large certified component at every index

Take $n=2^{k-1}$ and $\ell=m,r=0$. When $1\le m\le2^{k-2}$ every product term exceeds $2^{k-1}$ and $E_m<(2m)^m$. Hence
$$
        B_{m,0}(2^{k-1})>
                          (2^{k-2}/m)^m .
$$
For any fixed positive integer $a$, take $m=k^a$ for large $k$. This gives a certified divisor of at least $(1-o(1))k^{a+1}$ bits **at every sufficiently large index**, in polynomial time in $k$ for that $a$. The denominator is independent of the index. This strengthens the growth conclusion in [note 67](67-order-windows.md), whose construction can give factors well outside a short interval.

For several splits or widths one may take the lcm of the certified divisors. For two indices one can multiply the two resulting lcms and intersect with the input by gcd. If the residual after the intersection can be exhausted by trial division through a fixed polynomial bound, use the full local valuations for those primes in $N$ as in [note 56](56-square-offsets.md). This returns the exact gcd and the decision without constructing a central binomial.

All window products and corrections have $O(m(k+\log m))$ bits. The formula gives no polynomial evaluation for an exponentially long window. For primes $p>2m$ the correction removes nothing at $p$. The test therefore detects occurrences among the window factors but gives no reason why an arbitrary large prime dividing $N$ should occur. Knowing a large divisor need not disclose a single bit about a disjoint modulus.

## 4. Checks

[The exact test](super-catalan.csv) used every split for $1\le m\le32$ and all $\max(1,\ell)\le n\le96$. The 48,304 comparisons included 2,117 dyadic centers and 47,898 nonunit values of $B_{\ell,r}$. The integer identity and divisibility both held. For every odd prime dividing each correction and every split, the first power strictly above $m$ produced a witness. All 6,722 checks failed divisibility upon deleting one copy of the chosen prime from the correction, as predicted.

[The larger constructions](super-catalan-large.csv) combined two windows at each of 11 indices from 8 through 4096. After removing threes from their lcm to obtain $V$, take $N_+=V^2 3^{2\nu_3(C_k)}$ and $N_-=3N_+$. By construction $\gcd(N_-,C_k^2)=N_+$. The largest negative input had 1,574,602 bits. For $k\le16$ this gcd was also tested against an explicit binomial. The larger rows check construction sizes and the local contribution at 3. They rely on the proof for the large unknown factors. These are designed tests, with no claim of a factoring benchmark or of historical priority for the identity.
