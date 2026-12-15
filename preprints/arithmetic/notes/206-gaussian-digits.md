# A central Gaussian coefficient reads the reciprocal of a hidden period

Research derivation • 15 December 2026

The original [binary signature](01-signatures.md) used ordinary central binomial coefficients. There is a parallel signature in which the denominator being read is a **multiplicative order**. The denominator can change with a public choice of base. This supplies a second route to the carry information of [note 205](205-period-digits.md) using just central coefficients at powers of two, modulo the original integer. It also gives a precise stopping rule. The coefficient supplier is still expensive.

## 1. A coefficient with a short recursion

Let $N>1$ be odd, of bit length $b$, with at least two distinct prime factors. Choose a unit $a$ and set $x=a^{2^b}\bmod N$. For each prime $p\mid N$, $d_p=\operatorname{ord}_p(x)$ is the odd part of $\operatorname{ord}_p(a)$, since the latter divides $p-1$. First compute the saturation of $\gcd(x-1,N)$, replacing a divisor $g$ by $\gcd(g^b,N)$. A proper part gives a split. If it is $N$, all orders are one. Otherwise every $d_p\ge3$.

Put
$$
 A_1(T)=1+T,\qquad A_{2m}(T)=A_m(T)A_m(x^mT),\qquad
 U_i=[T^{2^{i-1}}]A_{2^i}(T).
$$
These are polynomials over $\mathbb Z/N$. The recursion gives $A_L(T)=\prod_{0\le j<L}(1+x^jT)$. Thus $U_i$ is the central Gaussian binomial coefficient at $x$ times the unit $x^{m(m-1)/2}$ for $m=2^{i-1}$. The product formula and the general root-of-unity specialization are classical. See [the q-Lucas statement in Lemma 2.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p1/pdf/#page=3). The exact local test below follows directly from the product.

## 2. The range in which a zero is one binary digit

For $L=2^i<pd_p$,
$$
 \boxed{\quad [p\mid U_i]=
  \left\lfloor\frac{2^i}{d_p}\right\rfloor
    -2\left\lfloor\frac{2^{i-1}}{d_p}\right\rfloor .\quad}          \tag{1}
$$
Write $d=d_p$, $L=kd+r$ with $0\le r<d$. Over $\mathbb F_p$, a complete orbit contributes $1+T^d$ because $d$ is odd. Consequently
$$
 A_L=(1+T^d)^k \prod_{0\le j<r}(1+x^j T).
$$
If $k$ is odd, $L/2$ has residue $(d+r)/2>r$ modulo $d$, so the coefficient is zero. If $k$ is even the coefficient is the product of $\binom{k}{k/2}$ and the central coefficient of the length-$r$ tail. The first is nonzero since $k<p$. The tail coefficient is a unit times $\prod_{j=1}^{r/2}(1-x^{r/2+j})/(1-x^j)$ and none of the exponents reaches $d$. The empty tail gives one. The finite product formula also follows by induction from multiplying by the final linear factor. This proves (1) without division by a possible nonunit in the computation.

For longer lengths a carry in $\binom{k}{k/2}$ can produce a spurious bit. It is essential to show that the decoder stops before this can matter.

## 3. The reader stops in time

Read increasing $i$ starting at one. A proper saturated gcd splits the input. On each common answer append zero if the gcd is one and one if it is $N$. The running binary integer $m$ is then $\lfloor 2^i/d_p\rfloor$ at every prime. When $m>0$, keep the odd integers in
$$
      2^i/(m+1)< d\le 2^i/m .
$$
Stop if this interval contains just one odd integer. Its endpoints are sufficient to do the test.

**Proof of termination.** Set $d=\min_p d_p\ge3$ for the proof only. Take $L$ the least power of two at least $d(d+2)/2$. Then
$$
  L<d(d+2)\le d(2d+1)\le\min_p p d_p ,
$$
since $2d_p\mid p-1$. The real numbers $L/d$ and $L/(d+2)$ differ by at least one. The separation from the preceding odd denominator is even larger. Thus by this index the common prefix either has split or specifies $d$ uniquely. All earlier tests obey (1). Also $d\le(\sqrt N-1)/2$ by using the smallest prime, so $L<N$ and the indices fit the original bit budget. For a common odd order $d$, the gcds of $a^{d2^j}-1$ with $N$ recover differences in the powers of two as $0\le j\le b$ varies.

The conclusion is unconditional for the supplied coefficient tests. In particular any polynomial-time implementation of the saturated zero support of these coefficients would give a **Las Vegas** factoring procedure without assumptions on the distribution of primes. Choose a random unit at each attempt. At two distinct odd primes the 2-adic valuations of the local orders are independent by CRT. In a cyclic group of even order each valuation has point mass at most one half, so the two valuations disagree with probability at least one half. If the odd orders differ the coefficient reader splits. Otherwise different valuations force a split on the subsequent squarings. Nonunits encountered in sampling can already supply a divisor. Primes and perfect powers are handled directly. This is a randomized consequence with verified answers, conditional on the missing fast coefficient computation.

## 4. Numerical evidence

At $79523$ with $a=2$, $x=39375$. The odd orders are 35 and 47. For lengths $2,4,8,16,32,64,128$ the central coefficients of the products are
$$
             39376,\ 24316,\ 69723,\ 64826,\ 49388,\ 0,\ 4496 .
$$
At 64 both primes have crossed their first period. At 128 the quotients are 3 and 2. The last gcd is 281. This separates the primes whose projective directions agreed in [note 202](202-period-parity.md).

At $637=7^2\cdot13$ with $a=2$ both odd orders are 3. The length-four coefficient is 91. A raw gcd would already split the input but would not mean that the **prime** answers differ. Saturation returns 637, correctly recording a common bit. At $432821$ both tested bases give common odd order 67. This is a valid common readout, with no assertion that these bases split that input.

[The census](gaussian-digits.csv) used all 3,030 odd integers through 8,191 with at least two distinct prime factors and the units among $2,3,5,7$. Of 9,368 cases, 5,885 triggered the preliminary identity check, 3,373 split in the coefficient phase and 110 reached a common odd order above one. The identity category includes both proper and full support. All 10,491 coefficients inspected passed the local zero test and the strict length bound. [Selected examples](gaussian-controls.csv) reached length 2,048.

The implementation multiplied truncated lists of coefficients of the full required lengths using integer packing. Intermediate lengths can be exponential in $b$. A short recurrence with substitutions does not by itself amount to a polynomial-time algorithm for its central term. Historical priority is not claimed for this application of the root-of-unity identity.
