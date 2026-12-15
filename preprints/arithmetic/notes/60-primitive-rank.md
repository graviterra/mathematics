# The exact rank of the coprime parity and a way to remove its scale

Research derivation • 14 December 2026

This note treats arbitrary odd $N>1$. Write $s=2^k$, $k\ge3$, and use the functions $h_s(m)$ and $\mathcal H(N,A,s)$ from [note 59](59-gauss-lift.md). For fixed $s,N$ consider the full vector of responses as the odd scale $A$ varies modulo $2s$, identifying opposite residues. A rotation of this vector is multiplication of the scale by a power of 5.

**Rank theorem.** The dimension over $\mathbb F_2$ of the span of the rotations is exactly

$$
 \boxed{ \max\left(0,\frac s4+2-E(N)\right)},\qquad
 E(N)=\sum_{p\mid N,\ p\ \mathrm{prime}}2^{\nu_2(p^2-1)-3}.
 \tag{1}
$$

Thus the whole experiment is zero if $E(N)\ge s/4+2$. At $E(N)=s/4+1$ the response is identically one. Each prime contributes once irrespective of its exponent. The dimension statement concerns the full vector, which can be exponentially long. Computing $E$ from the input has no general polynomial algorithm here.

## 1. The first cancellation and the second bit

For odd $m>1$ and $\gcd(a,m)=1$, define the flip count

$$
 F_m(a)=\#\{1\le x<m/2:\ [ax]_m>m/2\}.
$$

Write $F_m^*(a)$ for the same count restricted to $\gcd(x,m)=1$. Each lower-half unit is taken to a signed lower-half representative. Their absolute representatives form a permutation. Multiplying and canceling the unit representatives gives

$$
                   (-1)^{F_m^*(a)}\equiv a^{\varphi(m)/2}\pmod m.
$$

If $m$ has at least two distinct prime divisors then $\varphi(m)/2$ is a multiple of each $\varphi(p^e)$ for $p^e\parallel m$, since every other prime-power totient is even. By Euler's theorem and CRT the right side is one. If $m=p^e$, reduction modulo $p$ and Euler's criterion give $(a/p)$, since $p^{e-1}$ is odd.

Partitioning all representatives by their gcd with $m$ gives $F_m(a)=\sum_{d\mid m,\,d>1}F_d^*(a)$. Only prime powers matter modulo two. This proves $(-1)^{F_m(a)}=(a/m)$ for the Jacobi symbol, the generalized Gauss lemma. The unrestricted count is cheap by subtracting twice the floor sum with numerator $a$ from the one with numerator $2a$, summing over $1\le x<m/2$. For $m=1$ set $F_1(a)=0$.

In particular, when $(a/N)=-1$ and $N$ has at least two primes, there are an odd number of nonunits in the flip region, regardless of factor multiplicities. A global parity can be forced even before a single component is located.

For odd $A$, put $M=AN$ and write $B_a$ for the number of flips at multiplier $a$ among $x<M/2$ coprime to $N$. For $a$ coprime to $M$ the multiplication still permutes absolute representatives. For powers of two the relation to the parity of note 59 is exact.

$$
 B_{2^k}= B_2+B_{2^{k-1}}-2\,\mathcal H(N,A,2^k)\pmod4. \tag{2}
$$

To see it, use the indicator of a flip as a binary word on the representatives. The Hamming distance of the words for $2^{-1}\bmod M$ and $2^{k-1}$ is the flip count for $2^k$, by changing representatives via the first multiplier. The first word has the same weight as the word for 2 and selects exactly odd $x$. The second selects odd $\lfloor 2^k x/M\rfloor$. Their intersection has parity $\mathcal H$. This proves (2).

For $N=pq$ the counts $B_a$ are even, since $B_a=F_{AN}(a)-F_{Ap}(a)-F_{Aq}(a)+F_A(a)$ and the four Jacobi signs multiply to one. The extra bit in $B_a\bmod4$ is equivalent to a parity correction between successive multipliers, with the initial value of $B_2$ supplied. The scale ranges in (1) allow $A$ sharing factors with $N$.

## 2. Proof of the rank theorem

Work on the odd residues modulo $2s$ up to sign. The group has $s/2$ elements and 5 generates it. Indeed $\nu_2(5^j-1)=2+\nu_2(j)$ for positive $j$, first by taking $j$ odd and then by successive squaring. No power of 5 is $-1\bmod4$. In particular $5^{s/4}\equiv1+s\bmod2s$.

Let $T$ act on functions by $Tf(z)=f(5z)$ and write $\Delta=1+T$ over $\mathbb F_2$. We have $\Delta^{s/2}=0$. By the shift identity of note 59,

$$
 \Delta^{s/4} h_s=\epsilon,\qquad
 \Delta^{s/4+1}h_s=1,\qquad
 \Delta^{s/4+2}h_s=0 .
$$

The middle equality follows from $\epsilon(5)=1$. These equations determine the least annihilating power exactly.

For each $p\mid N$ let $\ell_p$ be an exponent representing $p^{-1}$ up to sign, modulo $s/2$. Then

$$
 \mathcal H(N,A,s)=
      \left(\prod_{p\mid N}(1+T^{\ell_p})h_s\right)(AN).
$$

This is inclusion-exclusion, since $h_s$ is even and periodic and the sum is modulo two. For nonzero $\ell_p$ in $[1,s/2)$, $1+T^{\ell_p}$ equals $\Delta^{2^{\nu_2(\ell_p)}}$ times a polynomial in $\Delta$ with constant one. Such a polynomial is invertible by nilpotence. This follows by first taking the odd part of $\ell_p$ and then squaring. The shift cost $2^{\nu_2(\ell_p)}$ equals $2^{\nu_2(p^2-1)-3}$ since exactly one of $p\pm1$ has valuation one and the other has valuation $2+\nu_2(\ell_p)$. If $\ell_p=0$ the factor kills everything and the displayed cost is at least $s/2$.

Consequently multiplication by all these factors reduces the least annihilating power by $E(N)$ down to zero, and rotation by $N$ does not affect it. For a vector $w$ of least annihilating power $r$, the vectors $w,\Delta w,\ldots,\Delta^{r-1}w$ are independent. Otherwise remove the smallest power occurring in a relation and invert the remaining polynomial with constant one. Their span equals the rotation span because $T=1+\Delta$. This proves (1).

A concrete sufficient condition for total cancellation is the presence of $p\mid N$ with $p\equiv\pm1\bmod 2s$. Several smaller contributions can have exactly the same annihilating effect. For example $s=8$ and $N=3\cdot5\cdot7$ give costs $1,1,2$ and rank zero. At $s=16$ the rank for the same $N$ is two.

## 3. Removing the scale with one additional prime

Suppose an algorithm evaluates only the unscaled bit $\mathcal H(M,1,s)$ on arbitrary odd moduli. It suffices to implement the scaled query with expected polynomial additional work. In the semiprime decoder only semiprimes and products of **three** distinct odd primes are then required.

For a chosen $A$ take an odd prime $L>N$ congruent to $A\bmod 2s$. By removing the multiples of $L$ and substituting $x=Ly$,

$$
       \mathcal H(LN,1,s)=\mathcal H(N,L,s)+\mathcal H(N,1,s).
$$

Periodicity of the unfiltered functions in inclusion-exclusion gives $\mathcal H(N,L,s)=\mathcal H(N,A,s)$. Thus the right two scales can be used interchangeably, with an additional unscaled query at $N$. If $A=1$, no prime or larger modulus is needed.

For the expected time bound a least-prime theorem alone would be insufficient. Put $Q=2s$ and take $X=2^{(b+10)^3}$ for $s\le2^b$. Use the smooth prime number theorem in progressions with possible exceptional term, [equations (11.6)–(11.7) in the UCL analytic number theory notes](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf#page=83), with a fixed nonnegative smooth weight supported in $(1,2)$ and of positive integral. All real characters modulo powers of two factor through 8, because the squares are precisely the units $1\bmod8$ once $Q\ge8$. This also follows from the cyclic description above. There are only finitely many possible real primitive conductors. Their nonprincipal L-functions are nonzero at one, so any exceptional term is smaller than the main term by a fixed power of $X$ as $b$ grows. The error $O(X\exp(-c\sqrt{\log X}))$ is $o(X/\varphi(Q))$ uniformly in the stated range. The prime powers of exponent at least two contribute at most $O(\sqrt X\log^2 X)$, also negligible. Thus there are $\gg X/(\varphi(Q)\log X)$ primes of the required class in $(X,2X)$ for sufficiently large $b$.

Sample uniformly from the progression in that interval and verify primality by [Agrawal, Kayal and Saxena](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/primality_journal.pdf). Success probability is $\gg1/\log X$, and the candidates have $O(b^3)$ bits. A uniform implementation can double the bit length after its square in unsuccessful trials at each stage. Once the bound applies, failure at a stage of bit length $h$ is at most $\exp(-c' h)$, summable even after allowing polynomially growing costs. This also accommodates the finitely many small inputs.

The reduction with arbitrary scales is deterministic. Removing the scale this way introduces randomness only in the auxiliary prime search. Neither argument computes the original unscaled parity from $N$ alone.
