# Ordinary multiplication suffices, including repeated primes

## Result and computational model

Let $K$ be odd and $m$ be any odd positive integer. Suppose we can compute the single bit
$$
 V(K,m,c)=\#\{y\mid K:1\le y<\sqrt K,\quad y\equiv c\bmod m\}\bmod2 .
$$
All divisors are positive. We will only need $m=1$ or powers of an odd prime of polynomial size in the original input length.

**Theorem.** A polynomial-time algorithm for $V$ would give deterministic polynomial-time factorization of all positive integers. Conversely factorization is not assumed to give an efficient algorithm for these restricted divisor counts. By [note 20](20-translated-halves.md), four queries for the second bit of a translated half-interval count suffice for each $V$. Consequently the exponent $r=1$ alone suffices in the modular rectangle problem of [note 12](12-parity-reduction.md).

The distinction between two kinds of powers is important. The algorithm can use an enlarged target $K=N^d$ with $d$ polynomially bounded. The modular equation in every query is just $xy\equiv n$. Neither variable is raised to a higher power. We do not assume the factorization of $N$, access to a giant binomial coefficient, or randomness.

The key difficulty is a composite like $45$. There are two divisors strictly between 1 and $\sqrt{45}$, so their ordinary parity vanishes. We must guarantee a detectable odd class somewhere, including cases with very many divisors.

## 1. An odd class is enough

Remove powers of two first and take $N\ge3$ odd, $b=\operatorname{bitlength}(N)$. For $K=N^d$ call the known powers $1,N,\ldots,N^d$ **excluded**. Subtract the ones smaller than $\sqrt K$ from each requested count in their own residue classes. This is a direct calculation using at most $d+1$ powers of $N$.

If some class modulo $m$ has odd remaining count, choose an odd prime $q$ of polynomial size. Split the class $c\bmod m$ into $c+jm\bmod mq$ for $0\le j<q$. At least one subclass still has odd count, found with at most $q$ queries. Repeat until the modulus exceeds $\sqrt K$. The surviving class has a unique eligible positive representative $y$ below $\sqrt K$. We can verify membership directly. When starting at a class modulo $q$ use the same $q$ throughout. When starting at modulus 1 we can just take 3.

Divide $y$ by $N$ repeatedly while possible, obtaining $z$. Since $y$ was not an excluded power, $z>1$. Since $z\mid N^d$, it has a prime factor in common with $N$. Since $N\nmid z$, one has
$$
                         1<\gcd(z,N)<N.
$$
This last step matters when $y$ contains every prime of $N$.

First query the unique class for $d=m=1$, excluding 1. For a squarefree composite with $s\ge2$ primes, the resulting count is $2^{s-1}-1$, which is odd. Thus if a composite is still undetected, at least one prime has exponent $e\ge2$. The procedure does not need to decide squarefreeness.

## 2. Forcing an odd class when a prime repeats

The following proof mentions a hidden prime to establish existence. The algorithm below tries the small auxiliary parameters without knowing that prime.

Suppose $p^e\parallel N$ with $e\ge2$. Take a prime $q\nmid N$ such that $q-1=r\ell$ with $\ell$ an odd prime greater than $e$ and
$$
                        p^r\not\equiv 1\bmod q .
$$
The map $\pi(x)=x^r\bmod q$ on the units modulo $q$ is multiplicative. Its image $G$ has order $\ell$. Indeed all images satisfy $X^\ell=1$ and $\pi(p)$ has order $\ell$, so its powers already give all possible images. Choose the unique even $d$ with
$$
                   0< d<2\ell,\qquad de\equiv-1\bmod\ell .
$$
The inverse of $e$ exists modulo $\ell$, and adding $\ell$ to an odd solution makes it even.

**Uniformity.** For the full set of divisors of $N^d$, every value in $G$ occurs an odd number of times under $\pi$.

To prove this, fix all prime exponents except the exponent of $p$. As that exponent runs from 0 through $de$, the images cycle through $G$ exactly $(de+1)/\ell$ times. This number is odd because $d$ is even and $\ell$ is odd. For each other prime of exponent $f$ in $N$, there are $df+1$ choices of its exponent in a divisor of $N^d$. All such numbers are odd. Multiplying gives an odd count at every image.

**The excluded powers cannot imitate uniformity.** Write $g=\pi(N)$. If $g=1$, the excluded powers have only one image. Otherwise they trace the sequence $1,g,\ldots,g^d$ with period $\ell$. Its length $d+1$ is not divisible by $\ell$, since
$$
                       e(d+1)\equiv e-1\not\equiv0\bmod\ell .
$$
The sequence consists of full cycles and a nonempty proper part of a cycle. Its image counts do not all have the same parity. In both cases there is an image with even excluded count and therefore odd remaining count.

An image class is a disjoint union of the ordinary residue classes modulo $q$ mapping to it. At least one ordinary residue class has odd remaining count. This conclusion was for all positive divisors. To obtain the required **lower half**, observe that the central divisor $N^{d/2}$ is excluded, and complementation $y\mapsto N^d/y$ preserves the remaining set. It sends a fixed nonzero class $c\bmod q$ to $N^dc^{-1}\bmod q$. If every lower-half class had even count, every upper-half class would also have even count, a contradiction.

Thus it suffices to try the $q-1$ nonzero lower-half classes. The algorithm has no need to compute $\pi(p)$ or even identify $p$.

## 3. Finding an auxiliary prime with a verifiable stopping condition

We use a result on shifted primes. [Kurlberg and Pomerance, *On the period of the linear congruential and power generators*, Lemma 19 and the proof of Lemma 20](https://math.dartmouth.edu/~carlp/PDF/par11.pdf#page=13) state the Baker–Harman bound that a positive proportion of primes $q$ have a prime divisor $\ell>q^{0.677}$ of $q-1$. Their next lemma discards primes where a fixed base has small order. Here the base is unknown and may grow with the input. We give the required uniform bound directly.

Double $X$ from 8. Put $Y=\lfloor X^{1/3}\rfloor$. Enumerate the odd primes $q\le X$ with a prime factor $\ell$ of $q-1$ satisfying
$$
                  \ell>b,\qquad \ell^2>q,\qquad r=(q-1)/\ell\le Y .
$$
Trial division of these small numbers suffices. Stop as soon as the distinct selected primes satisfy the explicit test
$$
                       \prod q > 2^{bY(Y+1)/2}. \tag{1}
$$
If any selected prime divides $N$, we can take that factor directly or recognize $N=q$.

Otherwise, for **each** prime factor $p$ of $N$, at least one selected prime has $p^r\not\equiv1\bmod q$. Indeed if they all failed for that $p$, their product would divide
$$
               \prod_{i=1}^Y(p^i-1)<2^{bY(Y+1)/2},
$$
contradicting (1). The selected prime can differ between factors. In fact at least one works simultaneously for every prime factor, since even the product of this upper-bound expression over distinct $p\mid N$ is at most $N^{Y(Y+1)/2}<2^{bY(Y+1)/2}$, using the product of the actual $(p^i-1)$ on the left.

**Polynomial bound.** Among the positive proportion of primes in the cited theorem up to $X$, discard those $\le\sqrt X$. For the rest, $r<q^{0.323}\le X^{0.323}<X^{1/3}$, and $\ell>X^{0.677/2}>b$ when $X\ge b^4$ and $b$ is sufficiently large. Also $\ell^2>q$. There are $\gg X/\log X$ such primes, so their product has bit length $\gg X$. The right side of (1) has bit length $O(bX^{2/3})$. For $X$ between $b^4$ and $2b^4$ this is $o(X)$. Consequently the doubling search stops at $X=O(b^4)$. For the finitely many smaller $b$ the same dominance as $X$ increases gives termination. No unknown asymptotic constant is used to declare the search finished.

All prime tests, products and comparisons in this step cost polynomially many bit operations. The product test itself only needs $O(X\log X+bY^2)$ bits. A practical search can try candidates as they appear. The bound is for certainty that the entire batch is sufficient.

## 4. Full procedure and cost

1. Try the ordinary lower-half parity with $K=N$, excluding 1. An odd answer gives a split by section 1.
2. Produce a certified batch as in section 3, handling divisors of $N$ directly.
3. For each selected $q,\ell$ and each $e=2,\ldots,b$, compute the even $d$ of section 2. For $K=N^d$ test the nonzero classes modulo $q$, removing excluded powers. Stop on any odd result and refine it by section 1.
4. If none succeed, $N$ is prime. A squarefree composite would have succeeded in step 1. Any remaining composite has a repeated prime, and the corresponding trial in step 3 must succeed. Prime inputs cannot produce a surviving divisor since all divisors of $N^d$ are then excluded.
5. Recurse on a proper split and its quotient, preserving multiplicities.

With $X=O(b^4)$, $d<2X$ and $K$ has at most $2bX$ bits. There are at most $bX^2$ initial class tests in step 3. A successful refinement takes $O(bX)$ levels, each with at most $X$ tests, allowing a constant extra factor for the base 3. The working moduli used in refinement have polynomial bit length. The recursion tree has at most $2b-1$ nodes. The powers $N^d$ are ordinary polynomial-length integers, and no coefficients $C_i$ are expanded.

For [note 12](12-parity-reduction.md), each ordinary rectangle in note 20 can be split at wraparound and then into polynomially many binary subcubes. This proves the claim about $r=1$ independently of access to the translated halves. For [the original predicate](01-signatures.md), apply the valuation formula once the factors are known.

## 5. Worked example

Let $N=45=3^2\cdot5$. The ordinary lower-half count after removing 1 is even. Take $q=11$, $\ell=5$, $r=2$ and $e=2$. Here $\ell>e$ suffices for the calculation, though the uniform search uses $\ell>b$. We have $3^2\bmod11=9$ of order 5 and $d=2$. Each of the five projected classes occurs three times among the 15 divisors of $2025$. All three excluded powers map to 1 because $45\equiv1\bmod11$.

Below 45 the nonexcluded divisors are $3,5,9,15,25,27$. The class $9\bmod11$ contains exactly 9. [The four translated counts](20-translated-halves.md) recover its parity. The original $N$ has the proper factor $\gcd(9,45)=9$.

## 6. Verification and limitation

* Direct finite cyclic counts checked 6,611 repeated prime components across all 6,203 odd inputs below 65,536 with a repeated factor. All 151,685 projected buckets had odd counts. In 288 trials $\pi(N)=1$. See [the replay guide](REPLAY.md).
* A separate search over 715 odd composites below 2,048 recovered a proper factor in every case, including 117 that used powers. These tests supplied the divisor-parity responses by enumeration. The code used known divisors only for this simulation and validation.
* The translated-half identity was audited separately using direct inverse counts. An end-to-end worked example appears above. We have no efficient implementation of the second-bit oracle for arbitrary starts.

The theorem reduces the required arithmetic to ordinary multiplication and one known location in the binary expansion of a count. It does not imply that this location is easy to read. A general polynomial-time evaluator for that bit would already solve classical factorization.
