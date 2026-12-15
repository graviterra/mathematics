# Covering shifted primes with differences of exponents

Research derivation and finite checks • 15 December 2026

The [reflection criterion](282-reflection.md) allows many representatives of an observation. It does not indicate how to construct the correct one from $N$. Here we instead generate the averages by finding one verifiable split. The construction exploits the fact that even total agreement at a power can retain a difference at an earlier squaring. The question is how to arrange at least one agreement cheaply.

## 1. A different sufficient condition for a difference search

[Umans and Wang, ISAAC 2026, section 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol399-isaac2026/LIPIcs.ISAAC.2026.59/LIPIcs.ISAAC.2026.59.pdf#page=10) propose a structured divisor cover for integer factorization with an extra ability to produce the prime factors of its differences. See also [their longer preprint](https://arxiv.org/pdf/2511.10851#page=16). The following version changes which numbers the differences must cover and allows randomness. The shifted-prime calculation with a known exponent is classical, as discussed in [Bach, Miller and Shallit, section 2](https://www.cs.cmu.edu/~glmiller/Publications/Papers/SumsofDivisorsPerfectNumbersandFactoring.pdf) and [note 186](186-local-support.md). The combination below concerns the cost of locating an exponent and handling an arbitrary collision returned by the search.

Suppose the odd current input $N$ has at least two distinct prime factors. Handle primes, even factors and perfect powers separately. Let $S,T$ be disjoint finite sets of nonnegative integers. Assume just
$$
       \exists p\mid N\ \text{prime},\quad
       \exists s\in S,t\in T,\qquad p-1\mid s-t.                \tag{1}
$$
The sets can depend on $N$ and are chosen before the random unit. A cover of $p-1$ for all primes up to $\sqrt N$ would suffice. For a fixed input many fewer differences can work.

**Claim.** Given efficient generation of the two lists of powers with recoverable exponent representatives, one trial on a uniform unit yields a proper divisor with probability at least $1/2$. No factorization of any exponent difference is required. The method never accepts an unverified factor. For complete recovery we need the hypothesis on each unresolved composite reached, or a separate method for those residuals.

* For the sampled unit $a$, form the distinct values of $a^s$ and $a^t$ modulo $N$, retaining one exponent for each. A collision modulo a prime survives removal of duplicate residues modulo $N$.
* Form the monic polynomial $\prod_{x\in a^S}(Z-x)$ and evaluate it at all points $y\in a^T$. A product tree and remainder tree cost quasi-linear ring operations in the two list sizes, as in [note 203](203-aligned-masses.md). A proper gcd of a value with $N$ is an immediate split. If a value vanishes modulo $N$, descend its product tree. Test one child by gcd. A proper gcd succeeds, a full gcd permits following that child, and a unit gcd forces the other child to vanish. At a leaf we have some $a^s=a^t\bmod N$. The descent uses linear additional ring operations by summing the degrees along the path.
* Write $d=|s-t|=2^v u$ with $u$ odd. Disjointness ensures $d>0$. Test the gcds of $a^{2^j u}-1$ with $N$ for $0\le j\le v$. Use **the same base** as in the search. If no split occurs, retry.

By (1) at least one evaluation has nonunit gcd. If a leaf is reached then the order of $a$ at every prime divides $d$, even if the leaf has no connection to the original witness. In particular the odd parts of the local orders all divide $u$. The first successful index at each prime $p_i$ is exactly $h_i=\nu_2(\operatorname{ord}_{p_i}a)$. As soon as two such indices differ there is a proper gcd. This sufficiency holds simultaneously for **all** possible choices made by the descent. No conditional independence of the selected leaf and the sampled base is used.

For $v_i=\nu_2(p_i-1)$, the distribution on $h_i=0,1,\ldots,v_i$ has numerators $1,1,2,\ldots,2^{v_i-1}$ over $2^{v_i}$, by cyclicity of the field units. Distinct primes are independent by CRT, also for nonsquarefree inputs. Two indices agree with probability at most $1/2$. More exactly for $t$ distinct primes and $w=\min_i v_i$ the probability that **all** indices agree is
$$
                 2^{-\sum_i v_i}\left(1+\sum_{j=1}^w2^{t(j-1)}\right).
$$
This only bounds failure from above. Earlier gcds can succeed even on tied levels. Uniform units can be sampled by rejection, with expected polynomial cost as in [note 272](272-binary-moments.md). A discovered nonunit can itself split the input. Under the small-generator hypothesis of note 186, trying each listed generator separately makes the conclusion deterministic, because some generator has unequal levels for a pair of primes.

## 2. Charging for the powers, including repeated values

For example let either list be described by an offset and a sum of $c$ arithmetic progressions with start zero, positive step and positive length. Use nonnegative parameters of bit length at most $L$, with all represented exponents also of at most $L$ bits. Let $M$ bound the larger cardinality of the two integer sets. Repetitions among representations are permitted. For the nontrivial steps each length is at most $M$.

To add a progression of step $e$ to a current set of powers $B$, build the set of translates for the first $k$ positions. Doubling the length takes the union of the current set and its multiple by $a^{ek}$. For $2k+1$ also adjoin the original $B$ times $a^{2ek}$. Process the length in binary, updating the multiplier by squaring and at most one multiplication by $a^e$. Every intermediate support has at most $M$ values because later progressions include zero. Deduplicate residues by sorting. Store for a new value a pointer to the old representative and the short progression index. Recover one exponent at the end by traversing the pointers. Copying $L$-bit exponents at every node would give a different bound.

This takes $\widetilde O((c+1)(M+L))$ operations of modular size plus the cost of preparing the descriptions and recovering a single difference. Here the soft bound absorbs powers of $\log(M+L+2)$ as well as polynomial factors in $\log N$. Store the original steps once. A selected representative can be rebuilt with $\widetilde O((c+1)L)$ bit operations for the index arithmetic. The halving test costs $O(L)$ modular operations. The small implementation below uses explicit exponents and is not an implementation of the pointer space bound.

In particular, **if** usable descriptions with $c=n^{o(1)}, L\le n^{\alpha+o(1)}, M\le n^{\beta+o(1)}$ are available for every needed scale $n=\lfloor\sqrt N\rfloor$ within the corresponding budget, and (1) holds on every required input, the expected bit cost for all splits is $N^{\max(\alpha,\beta)/2+o(1)}$. This is a conditional implication. Existence at infinitely many unlocated scales is insufficient for a uniform algorithm. [He and Sahai](https://arxiv.org/abs/2608.06681) rule out the proposed short one-dimensional progressions in the full-cover regime specified in their paper. Their result concerns a stronger coverage requirement than (1). No fast universal generator for (1) follows from this observation.

## 3. Finite tests

The [complete base census](shifted-cover.csv) used the elementary universal control $S=\{k,2k,\ldots,k^2\}$ and $T=\{0,\ldots,k-1\}$ at $k=\lceil\sqrt{\lfloor\sqrt N\rfloor}\rceil$. This has exponential size in the bit length. Every positive difference through $k^2$ occurs. On 234 odd inputs with at least two distinct primes through 767, every one of 69,592 unit trials had a collision. There were 54,620 splits at a point value, 12,304 inside a product tree, 1,008 through order levels and 1,660 failures. Every one of the 49,576 trials with unequal levels succeeded. There were another 18,356 successes with equal levels. The exact probability formula above matched each input separately.

[Note 284](284-quadratic-powers.md) constructs polynomial-size searches that succeed for a specified family. [Note 286](286-power-obstruction.md) proves that fixed polynomial lists of a broad type have exponentially small success probability on random balanced products.
