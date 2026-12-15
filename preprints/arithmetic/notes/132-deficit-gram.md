# Exact pair deficits give a common exponent on squarefree inputs

Research derivation • 14 December 2026

[Note 129](129-loss-and-deficit.md) associates an integer with the coherence of the two surviving qubits. How much more does that integer give us than the vanishing test? On squarefree inputs, access to that integer on legal queries at powers of the modulus suffices for zero-error randomized factoring in expected polynomial time. The proof works even when the valuation vectors are linearly dependent. This is an oracle reduction. The cost of obtaining the integer is the unresolved issue.

## 1. Turn the two losses into inner products

Remove powers of two by division. Let $N>1$ be odd, $b$ its bit length, $p$ run over its prime divisors, $e_p=\nu_p(N)$ and $v_p(i)=\nu_p(C_i)$ where $C_i=\binom{2^i}{2^{i-1}}$. Consider access to the function
$$
 D_M(i,j)=\Omega(M/\gcd(M,C_i C_j)).
$$
Here $\Omega$ counts factors with multiplicity. For $M=N^a$ this is $\sum_p(a e_p-v_p(i)-v_p(j))_+$. The original query returns only $[D_M(i,j)=0]$. Since $v_p(1)=0$, one exact query gives $w=D_N(1,1)=\Omega(N)$.

If an index $k=\max(i,j)$ is too large for the modulus, use [note 110, section 2](110-lifted-rows.md). The gcd with $2^k-1$ either splits $N$ immediately or allows a choice $P=2^k-1$ or $2^k-3$ coprime to $N$ with $P\mid C_k$. Use $PN^a$ in that individual query. Additivity across coprime factors and the zero deficit of $P$ preserve the integer answer. A split instead allows recursion on smaller inputs.

Form the mixed difference
$$
 K_a(i,j)=D_{N^a}(i,j)-D_{N^a}(i,1)-D_{N^a}(1,j)+D_{N^a}(1,1).
$$
For one prime with $x=v_p(i)$ and $y=v_p(j)$ its contribution is the number of pairs
$$
                 1\le t\le x,\quad 1\le u\le y,\quad t+u=a e_p+1.
$$
Indeed the mixed unit difference of $(a e_p-x-y)_+$ equals one on that diagonal and vanishes elsewhere. Sum over the rectangle. For $e_p=1$ every lattice point belongs to exactly one of those diagonals as $a$ varies. Thus for squarefree $N$ and $i,j\le J$,
$$
       G_{ij}=\sum_{a=1}^{2J}K_a(i,j)=\sum_{p\mid N}v_p(i)v_p(j). \tag{1}
$$
The bound $v_p(i)\le i$ justifies truncation. All oracle inputs have $O(bJ)$ bits. Writing $V_i=(v_p(i))_{p\mid N}$, the information in $G$ consists of ordinary inner products. It does not identify the coordinate system indexed by unknown primes.

## 2. A particular vector is forced into the span

The [binary digit identity](01-signatures.md) gives
$$
 s_p=\sum_{i\ge1}2^{-i}v_p(i)
     =\sum_{h\ge1}p^{-h}=\frac1{p-1}.
$$
The interchange holds by nonnegativity. Each coordinate of the tail past $J$ is at most $(J+2)2^{-J}$. Choose $J$, starting at $4b+16$ and doubling until both
$$
    2^J> N w (J+2)(wJ^2)^w,\qquad
    2^J> 2N^2 w J (J+2).                                         \tag{2}
$$
This is polynomial since $w\le b$ and the right sides have logarithms $O(b\log(bJ))$.

Use the Gram matrix to select independent columns $B$ from $V_1,\ldots,V_J$ spanning them all. A positive Schur complement is exactly the condition to accept the next column. The actual coordinates of $B$ remain unknown. Write $A=B^\top B$. Its positive integer determinant is at most $(wJ^2)^w$ by the Gram determinant bound. For a nonempty prime set there is a nonzero column by the first $b$ positions.

Let $\Pi=B A^{-1}B^\top$. Every coordinate of $(I-\Pi)s$ has denominator dividing $\det A\prod_p(p-1)$ and $\prod_p(p-1)\le N$. Yet its norm is at most $\sqrt w(J+2)2^{-J}$ by projecting away the finite dyadic sum. The first inequality of (2) makes that smaller than the least possible nonzero coordinate. Hence
$$
                            s=\Pi s.                              \tag{3}
$$
The argument determines one vector exactly without having to show that the unknown vectors span the entire space.

## 3. Compute the common exponent

For each accepted column index $k$ approximate $\gamma_k=V_k^\top s$ by $\sum_{i=1}^J2^{-i}G_{ki}$. Each error is at most $wJ(J+2)2^{-J}<1/(2N^2)$. The exact rational has denominator at most $N$. Distinct reduced rationals up to that bound are at least $1/N^2$ apart. Recover the unique nearest one by continued fractions.

Compute $c=A^{-1}\gamma$. By (3), $Bc=s$. Let $E$ be the least common multiple of the reduced denominators of $c$. The vector $B(Ec)$ is integral, so
$$
                       p-1\mid E\quad\text{for every }p\mid N.     \tag{4}
$$
Also $E$ divides $\det A\prod_p(p-1)$. The unknown integer matrix can be discarded entirely. This is the useful invariant of the unlabeled observations. The adaptive construction reads $O(wJ)$ Gram entries including the diagonal checks, or $O(wJ^2)$ deficit queries. Rational arithmetic has polynomial bit cost by the displayed determinant and denominator bounds.

## 4. From the exponent to factors

For a composite odd squarefree residual choose a uniform residue modulo it. A nontrivial gcd splits it. Retry at zero. For a unit write $E=2^s t$ with $t$ odd and test gcds of the residual with $a^{t2^j}-1$ for $0\le j\le s$. At each prime the first successful level is the exponent of 2 in the order of the random residue. At an odd prime the cyclic group has order $2^h u$ for $h\ge1$ and $u$ odd. The mass of level zero is $2^{-h}$ and of level $k=1,\ldots,h$ is $2^{k-1-h}$. No atom exceeds half. Two distinct primes have independent levels by the Chinese remainder theorem. With probability at least half conditional on a unit they disagree, giving a proper gcd. Nonzero nonunits succeed immediately. Repeat, verify every split, use [deterministic primality testing](https://doi.org/10.4007/annals.2004.160.781) at leaves and reuse $E$ on divisors. There are at most $b$ leaves. This proves an expected polynomial bound. No deterministic small list of bases is assumed sufficient.

## 5. Checks and boundaries

The [recovery table](gram-recovery.csv) contains 907 nonisolating triples from [note 128](128-private-columns.md) and 17 products of the first 2 through 18 odd primes. The simulation supplies the decoder with $N,w$ and answers to requested Gram entries computed from the known labels. All 924 reconstructed exponents were multiples of the required least common multiple and gave a proper split. In 911 rows they equaled the least common multiple. On the 18-prime product the ratio was 13,686. Every tested scan reached full rank. The dependent case rests on (3).

Separately [small controls](loss-controls.csv) computed the actual binomials only for indices through seven and checked 25,460 mixed differences in 1,962 ordered Gram entries. The direct binomials are a check on the simulation. The reduction never constructs them.

For repeated factors only diagonals $t+u\equiv1\bmod e_p$ are sampled. See [the precise span obstruction](135-mixed-span.md). [Note 133](133-sparse-loss.md) gives a deterministic reduction for all multiplicities by allowing a logarithmic number of losses on a single bank. [Note 134](134-signed-readout.md) gives a one-bit reduction with a different decoding operation.
