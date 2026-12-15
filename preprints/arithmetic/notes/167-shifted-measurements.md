# A small public modulus containing a shifted factor

Research derivation • 14 December 2026

The square root in [note 166](166-square-readings.md) gives a new way to use a second divisibility condition. The modulus in this note can be computed on **every input**, even without a public exponent or information about any group order. Its usefulness depends on the divisibility that actually occurs.

## 1. A deterministic split criterion

Let $N$ be odd and composite of bit length $b$. Even inputs can first be divided by two. Allow a polynomial-time list of triples $(d,c,h)$, $d$ a positive integer of polynomial bit length and $|c|,|h|\le b^C$ for a fixed $C$. For each triple compute
$$
                  M=\left\lfloor2\sqrt{N/d}\right\rfloor+h.
$$
Discard $M\le1$. Try $\gcd(M,N)$ directly. For sufficiently large $N$, $M<N$, so this either splits the input or leaves coprime moduli. Small inputs can be handled by trial division.

**Theorem.** A deterministic polynomial-time algorithm returns a proper factor if some proper divisor $P\ge N^{1/3}$ satisfies
$$
                    \boxed{\,2P-c\mid M\,}.                       \tag{1}
$$
The divisor can be prime, a prime power or a product of different primes. Only the input and list rule are needed. A proper split need not provide the same condition on both descendants.

To prove this take $x=2P$. Use the two monic tests
$$
                  (N,X),\qquad (M,X-c)
$$
in [the mixed modular agreement bound](30-mixed-residues.md). Since $N$ is odd the first gcd at the target is $P$. The second gcd is at least $2P-c\ge P$ for all sufficiently large inputs. Put $\beta=\log_N P$. The score is at least
$$
        \frac{(\log P)^2}{\log N}+
        \frac{(\log P)^2}{\log M}
                  \ \ge\ 3\beta^2\log N-O(1)
                  \ \ge\ \log P-O(1),
$$
because $M\le 3\sqrt N$ eventually. Try all dyadic bounds on $x$ through $4N$. One has log radius $\log P+O(1)$. The endpoint argument of note 30 covers the bounded loss. Test the gcd of each reconstructed integer with $N$. This proves the result. The same proof permits $\gcd(M,2P-c)\ge P/b^K$ for any fixed $K$. More generally if $M>1$ has $\log_N M=\gamma$, the two terms using agreement at least $P$ suffice already at $\beta\ge\gamma/(1+\gamma)$.

The distinction between $M$ and $N-1$ affects the time bound. A second agreement of size $P$ inside a modulus of size $N$ would only reach $\beta=1/2$ by this calculation. The square-root scale moves that point to $1/3$.

## 2. A multiplicative relation with an unknown additive error

Here is a sufficient condition on the factors for getting (1). Suppose $N=PQ$, $P\ge N^{1/3}$, and
$$
               Q=d s^2(P-c)+a,\quad s\ge1,\quad |a|\le b^K d s
                                                                  \tag{2}
$$
for some listed $d,c$ and an unknown integer $a$. The exponents $C,K$ are fixed nonnegative integers. The same list can always include every offset with $|h|\le 4b^K+4$ for large inputs. This guarantees a proper split.

Indeed
$$
        4N-ds^2(2P-c)^2=4aP-ds^2c^2 .
$$
For large inputs $Q\ge ds^2 P/2$ by (2), while $Q\le P^2$, so $s\le\sqrt{2P/d}$. Therefore
$$
 \left|2\sqrt{N/d}-s(2P-c)\right|
  \le \frac{4|a|}{ds}+\frac{c^2s}{P}
  \le 4b^K+o(1).
$$
Taking the floor costs less than one. Some offset therefore supplies $M=s(2P-c)$, as required. Neither $s$ nor $a$ occurs in the search. In particular $a$ itself may be exponentially large in $b$. There is no progression, primality, distinctness or coprimality hypothesis on the factors. This is a condition on one complementary pair of divisors. If $a$ is small enough to guess, the same identity also gives a direct equation
$$
            d c^2 s^3+(4N-dM^2-2ac)s-2aM=0,
$$
which is the source of the cubic in note 166. If it vanishes identically, then $a=c=0$ and $M=2sP$ already has the factor in its gcd for large $N$.

## 3. What was verified

The [twelve constructed inputs](shifted-measurements.csv) have 165 to 316 bits, with a designed composite divisor $P$. They use $d\in\{1,2,5\}$, $c\in\{1,3,5,7\}$ and signed errors with magnitude at most $ds$. Their successful offsets are zero or one. Every initial $\gcd(M,N)$ was one. For the largest positive error the last row uses
$$
        s=10\,096\,555\,561\,603,\qquad a=27\,267\,398\,754\,347 .
$$
The recorded searches used the qualifying public parameters and dyadic bound for each instance. They test one branch per instance. They do not time the exhaustive search over all possible parameters. The construction deliberately chooses a composite $P$ from two nearby primes. It makes no typical-case hardness claim.

For odd $M$ the finite calculations use $P$ as variable, with the modular roots zero and $c/2$ at $N$ and $M$ respectively. Each of the twelve dimension-18 lattice rows satisfied the exact two divisibility tests on its Taylor coefficients and gave an exact integer zero at the intended divisor. At the last example the scaled coefficient norm had 2,134 bits, below a required multiple of 2,166 bits. All stored rows are checkable by integer arithmetic independently of lattice reduction. The proof in section 1 works for even $M$ as well.

## 4. How many balanced pairs can have the exact reading?

For $X\le P,Q<2X$, even allowing a different positive integer $d$ on each pair, (1) with $M>1$ forces $d=O(1)$ and $M=s(2P-c)$ with $s=O(1)$ when the shifts and offsets are bounded by $b^C$. Indeed $M\ge 2X-b^C$, while $M\le4X/\sqrt d+b^C$. Once $P,c,h,d,s$ are fixed the possible $Q$ lie in the interval
$$
        \frac{d(M-h)^2}{4P}\ \le Q <
        \frac{d(M-h+1)^2}{4P}.
$$
Its length is bounded by an absolute constant for large $X$. Consequently only $O(X(\log X)^{2C})$ ordered integer pairs in this box can meet the exact condition. Allowing arbitrarily complicated integer choices of $d$ cannot remove this restriction. This is a bound on the particular full divisibility certificate, leaving open partial gcds and other measurements.

The [balanced census](shifted-census.csv) counts unordered pairs of distinct odd primes of equal width 6 through 12. It uses $1\le d\le8$, $1\le c\le7$, $-2\le h\le2$ and either orientation. The exact condition held for 519 of 45,731 pairs. At 12 bits it held for 214 of 32,385 pairs. This counts available exact certificates. It does not include direct gcd hits or partial agreements and does not run a lattice at each pair. See [replay details](REPLAY.md).

Thus these are public arithmetic measurements usable with arbitrary composite input. The present family has no universal sufficiency guarantee. The full growing exponent of note 162 and a guaranteed supplier on general inputs are both still open. This work has no formal verification or priority claim.

## 5. Partial agreements also have a counting limit for fixed lists

Consider the actual sufficient score of section 1 on odd $N=PQ$ in the same balanced box. Allow an additive loss of $O(\log\log X)$ in the score. Let $M>1$ and $g=\gcd(M,2P-c)$. The score condition implies
$$
     \frac{(\log g)^2}{\log M}\ \ge\ \tfrac12\log X-O(\log\log X)
$$
because the contribution from $N$ is $\tfrac12\log X+O(1)$. Since $g\le M$, this alone implies $g\ge X^{1/2-o(1)}$. If $d$ is at most a fixed power of $\log X$, we have $\log M=\log X+O(\log\log X)$, giving the stronger $g\ge X^{1/\sqrt2-o(1)}$.

Fix $d,c,h$ for the whole box. Suppose the required lower bound is $g\ge G$. For a fixed $M$, enumerate its divisors $u\ge G$ in the counting proof. There are at most $X^{o(1)}$ such divisors. To see this directly, for any $\eta>0$ and all primes $l\ge 2^{1/\eta}$, each exponent $j$ gives $j+1\le 2^j\le l^{\eta j}$. For the finitely many smaller primes the ratio $(j+1)/l^{\eta j}$ is bounded independently of $j$. Multiply over prime powers, using $M=O(X)$. Each congruence $2P=c\bmod u$ allows at most $2X/u+2$ choices of $P$. Thus at most $X^{o(1)}(1+X/G)$ choices remain.

The interval for $Q$ in section 4 has length $O(X/M)$ since $d(M-h)^2\le 4PQ\le16X^2$ and $M\ge G\gg|h|$. Counting integers in the interval costs $O(1+X/M)$. Sum this over $1<M\le 5X$ for a bound of $O(X\log X)$. The product bound is therefore
$$
           X^{1+o(1)}(1+X/G)
$$
pairs per triple. A polynomial number in $\log X$ of triples fixed for the box yields at most $X^{3/2+o(1)}$ pairs. For $d$ of polynomial magnitude in $\log X$ the bound improves to $X^{2-1/\sqrt2+o(1)}$. In this latter range one can count **all** permitted triples, including input-dependent choices.

These estimates concern the sufficient score for the indicated variable and two moduli. They do not count success by other lattice rows, by several measurements jointly, by a direct gcd or by choices of large $d$ that vary with the input outside a fixed list. This identifies a precise reason to investigate those alternatives.
