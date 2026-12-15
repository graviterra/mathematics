# Separating primes that cross a dyadic boundary together

Research derivation • 14 December 2026

[Note 73](73-babbage-window.md) identifies the first dyadic interval containing a prime divisor. Several primes may cross together. Here are two ways to recover all of them. In the first, the only input from a measurement is whether a **single** shifted binomial shares any factor with the modulus. The second uses more bits per sample, with all sample arguments and moduli fixed before the first response. Neither theorem gives a polynomial-time implementation of its measurements.

## 1. A single lower index serves every remainder class

Use $b$ for the bit length of the initial integer, $L$ the smallest power of two at least $2b$. Trial divide through $2L$ with multiplicities. Call the current residual $M$. Stop whenever it is one. All its primes exceed $2L$. Suppose $K=2^a$ is the first power of two reaching its least prime divisor $p_0$, so $K/2<p_0\le K$. Set
$$
 h=K/(2L),\qquad L<s\le2L,\qquad 0\le t<s,\qquad
 A=\left\lfloor\frac{tM+K}{s}\right\rfloor .
$$
All quantities except the floor are integers to begin with. In particular $h$ is a power of two. Then
$$
 \boxed{\gcd\!\left(M,\binom A h\right)>1
 \iff \exists p\mid M,\quad p\text{ prime},\quad p\le K,
                         \quad p\equiv-tM\pmod s .}              \tag{1}
$$
The same statement holds at every dyadic $2L\le K<p_0$, when the right side is always false.

**Proof.** The numerator positions $A-h<j\le A$ are carried by $d=sj-tM$ onto precisely the integers
$$
             K-sh<d\le K,\qquad d\equiv-tM\bmod s.
$$
Since $K/2<sh\le K$, this interval is positive and contains the entire upper half of $[1,K]$. All its nonunits modulo $M$ are themselves primes dividing $M$ because $K<2p_0$. Each is above $K/2$. Multiplication by $s$ preserves the gcd since $s$ is a unit, and $h!$ is a unit since $h<p_0$. This proves (1). In fact the gcd equals the product of the distinct primes in the indicated class. Only the nonemptiness bit is used.

To locate $K$, try powers of two from $2L$ upwards with $s=2L$, testing all $t$. Stop at the first nonempty row. This is guaranteed since the residue map permutes the classes. At that scale all other $s$ use exactly the same $h$. After one interval is recovered remove all copies of its primes. Repeat with the new residual. Only upper arguments with $O(b)$ bits occur. If desired, handle prime residuals by deterministic primality testing.

## 2. Decoding sets even with collisions

A row gives a set of residues, with no multiplicity. Here is a polynomial-time decoding proof with $s=O(b)$. For every prime $\ell\le2L$ take the largest power $q$ of $\ell$ at most $2L$, and put $s=q\lfloor2L/q\rfloor$. Then $L<s\le2L$. Project the row at $s$ down to $q$ to get the set $U_q$. A row used several times is queried only once. Write
$$
 D=\prod q=\operatorname{lcm}(1,\ldots,2L),\qquad
 w=\left\lfloor\frac{b-1}{a-1}\right\rfloor .
$$
The unknown set $P$ of primes in the interval has size at most $w$ since their product is less than $2^b$ and each exceeds $2^{a-1}$. The polynomial $F(X)=\prod_{p\in P}(X-p)$ is divisible modulo each $q$ by $f_q(X)=\prod_{u\in U_q}(X-u)$. Even if labels coalesce, one can choose one prime for each different label. No interpolation across nonunit differences is needed.

Construct the integer lattice of polynomials of degree at most $w$ divisible by each $f_q$ modulo $q$. Scale the coefficient of $X^j$ by $K^j$. For clarity, an unscaled triangular basis at degrees $0\le j\le w$ has leading coefficient
$$
                        A_j=\prod_{\deg f_q>j}q .
$$
Modulo each $q$ choose the row polynomial zero when $j<\deg f_q$ and $A_j X^{j-\deg f_q}f_q$ otherwise. The lower coefficients can be taken by CRT. These rows span the entire lattice because the leading coefficient of any permissible degree-$j$ polynomial must be divisible by $A_j$, by monicity. Subtracting its multiple of that row lowers the degree.

Apply [Lenstra, Lenstra and Lovász reduction](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) with parameter $3/4$. The first reduced vector is within a factor $2^{w/2}$ in Euclidean length of the shortest. The true polynomial is in the lattice with scaled coefficient sum of absolute values $\prod_{p\in P}(K+p)\le(2K)^w$. Thus the first vector represents a nonzero polynomial $G$ satisfying
$$
        |G(x)|\le \sum_j |G_j|K^j
            \le \sqrt{w+1}\,2^{w/2}(2K)^w < D
                           \quad\text{for }|x|\le K.             \tag{2}
$$
For the strict inequality, $a\ge4$ whenever there is a residual here. Since $\log_2(w+1)\le w$, the log of the middle bound is at most $(a+2)w\le2(b-1)$. Also $\binom{2L}L$ divides $D$ by counting carries, so $D\ge 2^{2L}/(2L+1)>2^{2(b-1)}$ for $L\ge2b$, $b\ge2$.

Each $G(p)$ at a true prime is divisible by all the pairwise coprime $q$ and hence by $D$. The bound forces it to equal zero over the integers. Factor the small-degree polynomial over the rationals and retain the integer roots in $(K/2,K]$ dividing $M$. No composite root can pass this last check since $K<2p_0$. This proves deterministic recovery. The lattice dimensions and bit lengths, including the modulus $D$, are polynomial in $b$. The short-vector argument uses the actual unknown polynomial as a length bound. It is related to [the mixed-congruence lattice](30-mixed-residues.md).

There are $O(b^2)$ bit queries per interval, including the search rows. The procedure with changing residuals factors every input. The reverse computation with factors supplied uses
$$
 \nu_p\binom A h=\sum_{j\ge1}
  \left(\lfloor A/p^j\rfloor-\lfloor h/p^j\rfloor-\lfloor(A-h)/p^j\rfloor\right).
$$
Hence these shifted nonunit bits and factorization are equivalent under deterministic polynomial-time Turing reductions. For an implementation based on trial multiplication, (1) still costs up to $h$ modular factors per bit. Here $h$ can be exponential. This is a different predicate from $[M\mid C_i C_j]$.

## 3. A second recovery with all samples fixed in advance

Return to the original input $N\ge2$. Choose $w$ maximal with $(w+1)!\le N$, an upper bound for the number of distinct prime factors. Let $K_*$ be the first dyadic integer with $K_*^2\ge N$. Supply the following batch, ignoring the trivial $t=0$ column of ones:
$$
       \boxed{B_{tN}(K)=\binom{tN+K}K\bmod N^w,\qquad
             K=2,4,\ldots,K_*,\qquad 0\le t<2w .}              \tag{3}
$$
Every lower index is a power of two. There are $O(bw)$ samples with at most $bw$ bits apiece. The following calculation recovers every prime and exponent.

Strip primes at most $2w$ completely. Write $M$ for the residual and $E=N/M$. Always remove full powers of recovered primes so $E$ stays coprime to $M$. Stop at $M=1$. Scan the existing $t=1$ column in order modulo $M$. Stop at the first departure from 1. Formula (1) of [note 73](73-babbage-window.md) applies with $m=M$ and $n=N$. In this case $h_p=p$ for each remaining prime. Thus if there is no departure, $M$ must be prime since a composite would have a prime at most $\sqrt M\le K_*$. Otherwise $K/2<p_0\le K$ for the least remaining prime.

Work now modulo $M^w$. In
$$
                   H(T)=\prod_{d=1}^K(1+TN/d)
$$
each factor has coefficients integral at every prime of $M$. For $d$ a unit modulo $M$, its linear coefficient is a multiple of $M$. The remaining positions are precisely the distinct primes of $M$ at most $K$, at most $w$ of them. Every term of degree at least $2w$ therefore vanishes. Interpolate this polynomial of degree below $2w$ from the supplied samples reduced modulo $M^w$. Differences of the interpolation nodes are units because all remaining primes exceed $2w$.

Denote the coefficients by $e_j$ with $e_0=1$. Through $j=w$ compute the power sums $T_j$ of the $N/d$ by
$$
             T_j=(-1)^{j-1}j e_j+
                    \sum_{i=1}^{j-1}(-1)^{i-1}e_i T_{j-i}
                    \pmod{M^w}.
$$
This follows from $H'/H$ as a formal power series. The coefficient at degree $w$ is available since $w<2w$. Now reduce separately at each exponent, as in [note 71](71-local-residue.md):
$$
        \boxed{[E^{-j}T_j]_{M^j}
                =\sum_{\substack{p\mid M\\p\le K}}(M/p)^j,
                         \qquad 1\le j\le w.}                    \tag{4}
$$
Brackets mean the least nonnegative representative. The unit positions vanish modulo $M^j$, and the remaining terms give the stated congruence. Even the first power sum is an equality of integers because there are at most $w$ primes and each exceeds $2w$, so $\sum p^{-j}<1/2$.

Apply the integer Newton identities to these ordinary sums. The monic polynomial with roots $M/p$ is obtained by dropping zero padding as in note 71. Recover the positive integer roots by sign-variation bisection or polynomial factorization. Divide $M$ by each root to recover the corresponding prime, remove each full power and reuse (3). The use of the original $N$ throughout is essential to keeping the queries fixed. The variable factor $E^{-j}$ removes everything stripped so far.

For example $N=42143=17\cdot37\cdot67$ uses successive dyadic endpoints $32,64,128$. The last pass has $M=67$ and $E=629$. Without the correction in (4) even the first sum would use $629\bmod67$ instead of one. Supplying the factorization makes the shifted nonunit tests in section 1 easy. No claim of such a converse for the **full residues** in (3) is needed or made.

## 4. Checks

The [shifted tests](dyadic-bands.csv) used 21 inputs and 554,262 nonunit bits. Twelve inputs used ordinary integer binomials and nine used modular numerator products. The decoder processed 1,418 projected sets including 101 with fewer distinct labels than primes. It recovered all 88 first-interval primes counted across inputs. The example with ten primes and 144 input bits lost labels in 39 projections. All final polynomial norm bounds were verified. These runs tested the first interval, including some inputs with powers and primes outside it.

The [batch tests](babbage-moments.csv) used 3,119 nonconstant samples on 22 inputs and recovered the full lists with multiplicity. All 249 exact integer moments agreed. Of the 33 interval recoveries, 17 involved more than one distinct prime. The implementation deliberately formed full integer binomials to test the identities and so incurs the very cost the research aims to avoid.

A preliminary call to the installed SymPy 1.14.0 Matrix LLL routine stopped on its internal size-reduction assertion on the first shifted input. The recorded runs instead used rational Gram–Schmidt arithmetic and checked all final size and Lovász inequalities from scratch. No conclusion about other versions or inputs follows from this. See [the replay instructions](REPLAY.md).
