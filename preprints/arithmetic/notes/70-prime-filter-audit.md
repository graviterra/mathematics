# Direct and simulated checks of the prime-gcd filter

Research derivation • 14 December 2026

[The deterministic reduction](69-prime-filter.md) uses two different operations. The first turns individual floor parities into signed coefficient vectors, using [note 64](64-small-grid-inversion.md). The second cancels a product over the primes and recovers the sparse vector of prime labels from part of its spectrum. The tests distinguish these two operations.

## 1. End-to-end parity tests

[The direct table](prime-filter.csv) covers 16 inputs, from 9 through 385, including repeated primes. At each input $N$ choose the first odd prime $c$ coprime to $N$. Scan all positions for both $N^2$ and $cN^2$. Retain exactly those whose gcd with the respective modulus is prime. For speed the set of prime divisors of each test modulus was tabulated first by trial division. The observed floor sums were then computed by direct iteration over those retained positions.

The routine of [note 66](66-small-grid-audit.md) built the rows at each modulus separately using zero total. The experiment used 3,676 actual parity values over 63 pairs of auxiliary tables. Both signed vectors at every prime were checked against the products in (1) and (2) of note 69, formed separately with the known factors. Eighteen tables had a vanishing frequency and were rejected. Every recovered histogram at an accepted prime matched the known prime labels with parity cancellation.

The integer reconstruction kept only the accepted histograms of maximum observed weight and used the squared-root polynomial of [note 65](65-small-grid-factoring.md). The experiment stopped once verified divisors exhausted the input. It recovered the correct distinct prime list on all 16 inputs. A production early exit should require primality of the returned bases in addition to complete division. The test compared these bases directly to the reference list. The proof in note 69 uses a larger nonadaptive product guarantee, which these runs did not exhaust.

For $N=385=5\cdot7\cdot11$, the input moduli are 148225 and 444675. Four of eight auxiliary prime tests were rejected. The final verified list used primes through 53, with maximum denominator 376 and 603 actual parity values. For $N=225=3^2 5^2$ the same rule used the two moduli 50625 and 354375, with 105 parity values and no frequency loss at the two auxiliary primes used.

## 2. Independent check of the frequency test

[The spectrum table](prime-spectrum.csv) used 22 integers and 88 different auxiliary primes, subject to the order and coprimality checks. This stage **supplied** the two coefficient vectors using a known prime list. The bound on sparsity used here was the true number of primes so as to exercise shorter groups. The direct and many-prime runs used the public upper bound.

Of 1,881 tested combinations, 220 had a zero denominator in the required range, always at the first frequency predicted by the order test. All 1,661 others recovered the exact parity histogram with 4,520 entries in total. A particularly useful control occurred at $1009\cdot1013$ and $\ell=337$. One has $1009+1013=6\cdot337$. The prime labels coincide up to sign, so their histogram is zero even though the needed denominator frequencies are invertible. This is why selecting the maximum histogram weight across primes is essential. A nonzero denominator certifies recovery of the parity histogram, with no guarantee that every prime is separately visible.

At a usable frequency $j$, the test evaluated both observed polynomials, retaining all $s$ coefficients in the group of order $s$. For a denominator $g$ with $g(1)=u\ne0$, write $w=g/u$. Its inverse was computed as
$$
                g^{-1}=u^{-1}\prod_{i=0}^{\log_2 s-1}w^{2^i},
$$
since $w^s=1$. Each product with the original denominator was checked against the identity. For each dyadic coordinate, Berlekamp–Massey on the $2w$ syndromes gave the least recurrence. Here $w$ in the syndrome count is the sparsity bound. Evaluating the characteristic polynomial at every candidate root gave the labels. The test required the root count to equal the recurrence length and regenerated every syndrome.

## 3. Many primes

[The larger table](prime-many.csv) deliberately tests inputs for which expanding the full squarefree-divisor formula is impractical. Take the first $t$ odd primes and multiply them, with $t$ from 4 to 128. Use known factors to build $D_0$ by repeated binary vector updates, then form $A,B$. No list of squarefree divisors is generated. Choose the auxiliary field with the factors supplied for design, as detailed in the replay instructions.

At $t=128$ the product has 999 bits and the public upper bound is 146. The squarefree expansion has $2^{128}$ terms. At $\ell=4099$ the signed group has order 2049 and a root of that order lies in degree 22 over $\mathbb F_2$. The two inputs had 1,040 and 1,004 occupied classes. Their combination gave a product vector with 990 occupied classes. The decoder recovered all 128 prime labels from 292 frequency samples per vector. In this experiment $\ell$ exceeded twice the largest input prime, so one table already distinguishes the integer labels. This is a test of decoding and cancellation, with factors provided to construct the data. It does not demonstrate an efficient implementation of the defining parity.

## 4. What failed to give a direct evaluator

* In the earlier [singular quotient](05-origins.md), the polynomial $f(Y)=(1+Y)^N-1$ reduces at $p^e\parallel N$ to $((1+Y)^{N/p^e}-1)^{p^e}$ modulo $p$. Ordinary differentiation therefore annihilates it at every such prime. Dividing the formal derivative by $N$ over the integers first gives $(1+Y)^{N-1}$, whose constant term is one in every component. Neither calculation gives the first surviving index of $f$.
* There is a precise residue behind the derivative attempt. For squarefree $N$ and $q=N/p$, the rational differential $X^{N-1}dX/(X^N-1)$ in characteristic $p$ has residue $1/q$ at $X=1$. Indeed write it as $(X^q/(X^q-1))^p dX/X$ and put $Y=X-1$. The Laurent series before taking the power has just one negative term $1/(qY)$. The resulting order $p$ pole contributes $1/q$ to the residue by the geometric series for $1/(1+Y)$, and regular terms contribute none. Multiplication of $X$ by a $q$-th root preserves the differential. All $q$ poles have the same residue, whose total is one. Thus just the global residue loses exactly the distinction sought. Recovering a local residue from a compact description is still open here.
* A direct use of the [super Catalan identity](68-super-catalan.md) with $n+r$ divisible by $N$ indeed kills the contribution of $S(n-\ell,\ell+r)$ at every required odd prime-power level. This follows from the same complementary-residue calculation as its sharpness proof. The shortest nonnegative $r$ has size $[-n]_N$, which may be a positive fraction of $N$. For instance $n=2^{b-2}$ and $N=2^b-1$ give $r=3\cdot2^{b-2}-1$. The displayed product calculation remains expensive in that case. It also does not by itself discard contributions above the required levels.
