# Preserving the exact answer while enlarging the modulus

Research derivation • 14 December 2026

**Universal reduction.** Fix any integer $d\ge1$. A polynomial-time procedure for inputs satisfying

$$
             \max(i,j)^{d+1}\le\operatorname{bitlength}(N)
$$

would give a polynomial-time procedure for **all** inputs. This holds with arbitrary prime multiplicities, even moduli and equal indices. The construction uses no oracle for factoring or for the value of a coefficient. Equivalently, any fixed positive power of the input length as an allowed upper bound on the indices would suffice.

The easy range $j=O(\log b)$ follows by checking primes through $2^j$. The theorem leaves a real gap between a logarithm and an arbitrarily small fixed power. Padding far enough to turn a general $j$ into $O(\log b')$ would itself require writing an exponentially long modulus.

## 1. A supply of known divisors

Write $1\le i\le j\le b$, $B=2^j$. Choose $m$ with $2m\le B/2$. For $0\le k<m$ form

$$
          U_k=B-(2k+1).
$$

Remove every prime factor at most $2m$, with all multiplicities, by small trial divisions. Call what remains $D_k$. No factorization of the residual is required.

* The $D_k$ are pairwise coprime. A shared prime would divide a nonzero difference smaller than $2m$.
* Every $D_k$ divides $C_j$. For $p^h\mid D_k$ the quotient $\lfloor B/p^h\rfloor$ is $U_k/p^h$ because $2k+1<p$. That integer is odd. Consequently each required level contributes one in the [valuation formula](01-signatures.md). This proof includes prime powers.
* Discard $D_k$ if $\gcd(D_k,N)>1$. Put $D$ equal to the product of the retained integers. Then $\gcd(D,N)=1$ and $D\mid C_j$.

This gives the exact equality of decision bits

$$
        \boxed{[N\mid C_iC_j]=[ND\mid C_iC_j].}
$$

In fact $\gcd(ND,C_iC_j)=D\gcd(N,C_iC_j)$. Coprimality with $N$ is essential to this construction.

## 2. Proving that a lot of the product survives

Assume $m\ge24(b+1)$ and $j\ge12(1+\lceil\log_2 m\rceil)$. The latter implies the size requirement on $B$. Initially the product of the $U_k$ has logarithm at least $m(j-1)$ in base two.

For an odd prime $p\le2m$, let $a_p=\max_k \nu_p(U_k)$. At level $h\le a_p$ the indices divisible in the sense $p^h\mid U_k$ form one residue class modulo $p^h$, since 2 is invertible. Their number is at most $1+\lfloor(m-1)/p^h\rfloor$. Thus

$$
             \sum_k\nu_p(U_k)\le a_p+\nu_p((m-1)!).
$$

Each $a_p\log_2 p$ is at most $j$. At most $2m/3+1$ odd primes are at most $2m$. Indeed among the $m$ odd integers from 1 through $2m-1$, at least $\lfloor m/3\rfloor$ are divisible by 3, and 1 is not prime. This accounts for the possible prime 3. Removing the small factors therefore loses at most $(2m/3+1)j + m\log_2 m$ bits of logarithm.

At most $b$ residuals can share a prime factor with $N$ because their nontrivial prime supports are disjoint. Discarding them loses at most $bj$. In total

$$
 \log_2 D\ \ge\ (m/3-1-b)j-m(1+\log_2 m)
        \ \ge\ \tfrac5{24}mj \ >\ mj/6 .
$$

The upper bound $\log_2 D\le mj$ follows directly from the construction. All sizes are proved without a distributional assumption on primes near $B$.

## 3. Full reduction

Choose $m=24(b+1)^d$ for the fixed integer $d$. If $j<12(1+\lceil\log_2 m\rceil)$, then $2^j$ is polynomial in $b$. Trial divide through $2^j$, retaining prime valuations, and compare by the digit formula. Any remaining factor greater than one forces a no because both coefficients have all their primes at most $2^j$. If a single output instance is required, send a known yes to $(2,1,1)$ and a known no to $(3,1,1)$.

Otherwise construct $ND$ as above, keeping both indices unchanged. Its bit length $b'$ satisfies

$$
        j^{d+1}\le mj/6 < b' \le b+mj .
$$

The first inequality uses $j\le b$. All trial divisions, gcds and products cost polynomially many bit operations in the original $b$ for fixed $d$. This is a deterministic many-one reduction. The output is allowed to have many prime factors. No assertion is made here about preserving a semiprime promise.

A successful general approach cannot rely only on the indices forming a small fraction of the modulus bit length. The divisors just constructed can account for almost all the visible bits while the original divisibility question survives exactly in the rest.

## 4. Measurements

For $3\le j\le12$, every $j$-bit $N$, every $1\le i\le j$ and $m\in\{2,4,8,16,32,64\}$ with $2m\le2^j$, we checked $D\mid C_j$, coprimality, and the decision identity. The divisibility construction works even in this slightly wider range of $m$ where the size bound is not asserted. There were 24,448 triples $(j,N,m)$, of which 24,309 produced $D>1$. All 269,816 explicit coefficient comparisons agreed. The 161,368 positive answers include repetitions of input pairs across different choices of $m$.

Four larger constructions used $i=1$, $j=b$, $m=24(b+1)$. At $N=2^{256}-1$ the known yes follows from the odd quotient at every required level. The padded modulus had 1,506,659 bits. At $N=3^{161}$, also 256 bits, $C_{256}$ contributes only 94 factors of 3 and $C_1$ contributes none. The padded modulus had 1,506,889 bits and the answer remains no. See [the measurements](padding-checks.csv). Large coefficients were never formed. The individual padding factors were constructed explicitly. The decision after padding follows from the theorem.

## 5. Relation to the middle window

[Note 10](10-middle-window.md) keeps a balanced semiprime unchanged and needs only decisions in an interior range to recover it. Here the modulus changes and the indices stay fixed. Combining the two gives reductions of balanced semiprime factorization to very small relative indices on **general** moduli. Neither reduction is a classical algorithm for computing the requested bit on those moduli.
