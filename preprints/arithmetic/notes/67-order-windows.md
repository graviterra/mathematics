# A common divisor of a growing block of consecutive coefficients

Research derivation • 14 December 2026

Here $C_k=\binom{2^k}{2^{k-1}}$. This is a direct result about the requested integers. It does not require any of the parity queries in [note 65](65-small-grid-factoring.md).

## 1. The block

Write $n=2^t u$, with $u$ odd and $t\ge3$. Choose $3\le h\le t$ and put
$$
       r=2^{h-1}u,\quad U=2^r-1,\quad
       W=\frac{2^n-1}{2^r-1}.
$$

**Consecutive divisibility theorem.** Every divisor $D>1$ of $W$ has an odd quotient $\lfloor 2^{n-j}/D\rfloor$ for every $0\le j\le h$. In particular
$$
               \boxed{ W\mid\gcd(C_{n-h},C_{n-h+1},\ldots,C_n). }
$$
The same proof works at every positive index congruent to any of those indices modulo $n$.

For $n=2^t$ the conclusion at $h=t$ is that $2^{n/2}+1$ divides $t+1$ consecutive coefficients ending at $C_n$. At $h=t-c\ge3$ one gets the larger common factor of bit length $n-n/2^{c+1}+1$. For example $n=64,h=4$ gives
$$
              \frac{2^{64}-1}{255}\mid \gcd(C_{60},\ldots,C_{64}).
$$

A standalone factor $W$ can have fewer than $n$ bits, so not every observation in this display is itself a legal query at modulus $W$. Section 3 gives legal inputs and uses the same property inside larger moduli.

## 2. Proof

First $\gcd(U,W)=1$. Reducing the geometric sum $W$ modulo $U$ gives $n/r$, a power of two, while $U$ is odd. For each prime $p\mid W$, the multiplicative order of 2 modulo $p$ divides $n$ and does not divide $r$. Its odd part divides $u$. Hence $2^h$ divides that order and $p\equiv1\bmod2^h$.

This is where **one more power of two** becomes available. Since $h\ge3$, we have $p\equiv1\bmod8$, so 2 is a quadratic residue by the [supplementary law](https://dlmf.nist.gov/27.9). Writing $2$ as a square modulo $p$ shows that its order divides $(p-1)/2$. Thus
$$
                     p\equiv1\bmod 2^{h+1}.
$$
The conclusion passes to **all** divisors of $W$ with their full multiplicities.

For $D>1$ dividing $W$ write $y=(2^n-1)/D$. Then $y\equiv-1\bmod2^{h+1}$, and
$$
    \left\lfloor\frac{2^{n-j}}{D}\right\rfloor
       =\left\lfloor\frac{y+1/D}{2^j}\right\rfloor
       =\left\lfloor\frac{y}{2^j}\right\rfloor .
$$
The low $h+1$ bits of $y$ are all one. Apply [the valuation identity](01-signatures.md) at $D=p,p^2,\ldots,p^e$ for every $p^e\parallel W$. All the required levels contribute. For the periodic extension, replacing a positive exponent by a congruent positive exponent modulo $n$ preserves the power of two modulo $D$. Both powers are even and $D$ is odd, so their residues modulo $2D$ also agree.

The extra bit from quadratic residuosity is material. Knowing only $D\equiv1\bmod 2^h$ gives the first $h$ bits by this reasoning. It does not settle the last one.

## 3. Legal decisions and exact gcds

For $N=2^n-1$ the bit length is $n$. At any positive index $k$ divisible by $r$, $U$ divides $C_k$. Indeed for every $D>1$ dividing $U$ the even integer $2^k$ has remainder one modulo $D$, giving an odd quotient. Consequently
$$
             2^n-1\ \mid\ C_{n-j} C_k,\qquad
          0\le j\le h,\quad 1\le k\le n,\quad r\mid k.              \tag{1}
$$
This includes widely separated indices, for example $C_{n-3}C_4$ for every $n$ that is a power of two at least 8. The stronger modulus $(2^n-1)W$ divides $C_{n-j} C_n$, since both coefficients supply $W$ and $C_n$ supplies $U$. More generally $W^2$ divides any product of two coefficients in the block, including repeated indices. The bit length of $W^2$ exceeds $n$ because $r\le n/2$ and $W>2^{n-r}$.

For any second index $k$ one has the exact identity
$$
 \gcd(2^n-1,C_{n-j}C_k)
     =\frac{2^n-1}{\displaystyle\prod_{p^e\parallel U}
           p^{\max(0,e-\nu_p(C_{n-j})-\nu_p(C_k))}} .                 \tag{2}
$$
Only the factors of $U$ occur on the right. In particular if $r\le K\log_2 n$ for any fixed $K$, trial division of $U$ and the local valuation sums take polynomial time in the input length. One can recognize the family by checking $N+1$ for a power of two and computing $t,u$. No factorization of $W$ is used. For $N=2^{40}-1$, $h=3$ and $k=1$, the decision at $i=37$ is negative. Here $U=2^{20}-1$ and the missing factor is 31.

## 4. Several large, disjoint divisors of one coefficient

For a fixed index $k$ use every $h\ge3$ satisfying $2^h\mid k+h$, and form $W(k+h,h)$ as in section 1. The following product divides $C_k$:
$$
             (2^k-1)\prod_{\substack{h\ge3\\2^h\mid k+h}}
                               W(k+h,h).                             \tag{3}
$$
There are only logarithmically many positions to check since $2^h\le k+h$. The factors are pairwise coprime. If the same prime occurred at shifts $h>h'$ (allow $h'=0$ for the initial factor), its order would divide both $k+h$ and $k+h'$, yet would be a multiple of $2^h>h-h'$. This is impossible.

The ratio between the bit length of this explicit divisor and $k$ is **unbounded**. Take $h_1=3$, $h_{j+1}=h_j+2^{h_j}$ and $k=2^{h_s}-h_s$. Each $h_j$ with $j\le s$ qualifies, since all later increments are multiples of $2^{h_j}$. Each corresponding $W$ exceeds $2^{k/2}$. The argument proves unboundedness, though the sequence grows extremely quickly. At $s=2$ we get $k=2037$ with shifts 3 and 11.

For a general input one can intersect $N$ with the **product** of the two certificates (3) for $i$ and $j$ using gcd. Outside primes still dividing the residual quotient, all required valuations are covered. If the remaining primes are found, for example by trial division up to a polynomial bound that exhausts the residual, check their **full** exponents in $N$ using the local formula. This prevents double counting when a prime was partly certified or appears in both coefficients. The intersections can also be combined with [note 56](56-square-offsets.md) by taking lcms for multiple certificates of the same contribution. Formula (3) is a fixed list for each $k$, so the coverage limitation at the end of that note still applies.

## 5. A boundary and two audits

One more coefficient to the left can genuinely fail. At $n=8,h=3$, $W=17$ and $C_4=12870$ has remainder one modulo 17. For $n=32,h=3$, one required level fails at the extra index 28 but the full divisibility still holds. For instance $17\mid W$ and $\lfloor 2^{28}/17\rfloor$ is even, while a higher level contributes. A missing required bit alone is not a negative decision.

[The block test](order-windows.csv) covered 40 parameter pairs, 159 prime-power levels in the various $W$ and 783 predicted bits, with no errors. It includes $17^2$ in the cases $n=136,272$ at $h=3$. At the extra position $j=h+1$, there were 56 missed levels across 30 rows. Thirteen rows had an actual deficit after counting all higher levels. Exact binomial arithmetic was also checked for $n\le16$.

[The decision test](order-decisions.csv) compared (2) with full factorization on 10,800 ordered trials, over 22 parameter pairs with $r\le4\lfloor\log_2 n\rfloor$. The two calculations agreed on the complete gcd each time, including 10,774 positive and 26 negative decisions. Some index pairs occur at more than one value of $h$. The full factorizations are reference data for the checks, not inputs to the fast calculation. The [replay instructions](REPLAY.md) give the parameter sets and primality verification.
