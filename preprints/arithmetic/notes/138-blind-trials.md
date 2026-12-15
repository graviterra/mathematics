# Blind trials on fresh, disposable RSA products

Research record • 14 December 2026

**Result.** The new short-relation method recovered the six products constructed around its grid and none of the ordinary random products. A separate low-bit calculation recovered all four products with deliberately shared low bits. A larger conventional multiplier search recovered the two smallest random products. The other eleven factor pairs remained hidden. No claim about general RSA factorization follows from the large structured examples.

## 1. Test design and separation of information

A separate generator created 23 fresh offline test keys, with public exponent 65,537. It retained the factors, checked a round trip on the integer 42, and released [the public products, ciphertexts and commitments](blind-public.csv). Each commitment is SHA-256 of the ASCII decimal string N:p:q with no spaces or newline and $p<q$. The solver used the public moduli for splitting. Family labels and widths were available to the solver. Commitments and ciphertexts were used for verification. No third-party or deployed keys were involved.

The generator reported independent system randomness, SymPy 1.14.0 primality testing and 48 additional strong Miller–Rabin rounds on independent random bases per accepted prime. It excluded factors congruent to one modulo 65,537, checked distinct factors, the exponent condition, the round trip, and pairwise coprimality of the moduli. These are probable-prime checks. The multiplication and commitment matches for recovered factor pairs are exact.

| Group | Construction | Modulus lengths in bits | Initial splits | Additional splits |
|---|---|---|---:|---:|
| A | Independent uniform odd prime candidates of equal prescribed width | 63 through 2,048 | 0/13 | 2/13 |
| B | Both factors share a random low block of $\lceil0.56w\rceil$ bits at width $w$ | 127, 256, 511, 1,024 | 4/4 | 0 |
| C | Near a dyadic center with narrow remainder range | 240, 480, 960 | 3/3 | 0 |
| D | Near a dyadic center with two larger carries | 600, 1,200, 2,400 | 3/3 | 0 |

For C and D put $P=2^a$, $L=2^{a/3}$, $U=L^2$, $T=2^{\lfloor a/60\rfloor}$. The generator formed $p=P-mU+r$ and $q=P+mU+s$. In C the three $a$ values were 120, 240 and 480, with $1\le m<T$ and positive odd $r,s<L/2$. In D they were 300, 600 and 1,200, with $T/2\le m<T$ and positive odd $r,s<LT^2/8$. It drew $m$ once uniformly and sampled the offsets independently by rejection. Neither the multiplier nor the offsets were disclosed to the solver. The two groups deliberately test the geometry of [note 137](137-two-free-carries.md).

## 2. Which calculation found what

The [first pass](blind-splits.csv) used the small odd part of the gap from [note 94](94-odd-gap.md), a bounded two-carry search from [note 97](97-signed-suffixes.md), two bounded modular powering controls, and the nine-dimensional calculation in note 137 with a public proximity check. Group B was recovered by the gap method. Both the two-carry search and the new lattice recovered group C. Only the new lattice recovered group D among these tests.

| Label | Recovered $m$ | Product carry $y$ | Combined carry $z$ |
|---|---:|---:|---:|
| c120 | 1 | 0 | 0 |
| c240 | 10 | 0 | 0 |
| c480 | 17 | 0 | −5 |
| d300 | 25 | 15 | 1,661 |
| d600 | 1,001 | 4,123,103,678 | 58,073,868 |
| d1200 | 810,126 | 3,047,141,716,344,313,468,493 | 45,881,494,807,592,574 |

In each case the shortest zero-residual reduced row gave a verified split. The d1200 row compresses a 72-bit product carry and a 56-bit combined carry into one recovered relation. The maximum displacement from $P$ exceeded $U$ in all six cases. A finite example exceeding the unit bound can still be reachable by a different cutoff or by enumerating small parameters. No comparison of fastest runtimes is intended.

The initial [multiplier control](blind-scales.csv) also missed every A input. After observing this, a [larger search](blind-extra.csv) restricted to the two smallest random products found
$$
 \begin{aligned}
 5{,}921{,}247{,}096{,}572{,}195{,}347 &=2{,}186{,}356{,}639\cdot2{,}708{,}271{,}373,\\
 7{,}350{,}981{,}038{,}491{,}872{,}937 &=2{,}604{,}748{,}567\cdot2{,}822{,}146{,}111 .
 \end{aligned}
$$
This was a separate conventional square search. The added budget was chosen after the first misses. These two successes must not be credited to the lattice.

The ordinary random moduli failed the public screen for the grid calculation. After the first scoring, I also [removed the screen](blind-unfiltered.csv) and applied the lattice directly to the eleven still-hidden A products at six distinct scales each. No basis row passed factor verification in 66 trials. This follow-up used no answers for the hidden factors. The scales and costs are recorded in [REPLAY](REPLAY.md).

## 3. Original binomial decisions before seeing the factors

This was a separate experiment. For each of the 17 A and B products use the supplied equal factor width $w$, also given by $\lceil b/2\rceil$ on these inputs. Use all 21 unordered pairs with repetitions among the indices $w+1,\ldots,w+6$. No result of the factor searches enters this test.

For the smaller prime the integer variable $x$ lies in
$$
      \max(2^{w-1}+1,\lfloor N/2^w\rfloor+1)\le x\le\lfloor\sqrt N\rfloor.
$$
For $V=2^{w+c}$ the first quotients are $\lfloor V/x\rfloor$ and $\lfloor Vx/N\rfloor$ at the true pair. No prime square contributes at these widths. Partition at the jumps of both functions for all six $c$. A positive answer at a point requires that at least one of the two first quotients is odd for each of the two primes, using the same $x$ for both. Announce a bit only when it is constant over every piece. The true smaller factor is included. The larger factor need not be integral at other points in the interval, which only makes the test conservative. There are a bounded number of intervals for this fixed choice of offsets. This is an application of the partition principle of [note 119](119-rational-decisions.md).

The [locked decisions](blind-decisions.csv) use $-1$ for an abstention. The generator independently scored them by counting carries of $2^{i-1}+2^{i-1}$ in each hidden prime base, checking against the power quotient formula.

| Group | Queries | Correct yes | Correct no | Wrong | Abstained |
|---|---:|---:|---:|---:|---:|
| A | 273 | 16 | 20 | 0 | 237 |
| B | 84 | 0 | 3 | 0 | 81 |

The generator reported 131 true and 187 false answers in the 318 abstentions. Every A product received at least one declared bit, including the 2,048-bit product. These are decisions made with a width promise. They do not recover the factors. The [aggregate score](blind-score.csv) records independently reported totals. The unknown factors and individual withheld answers for the eleven unresolved products were not released to the solver.

## 4. Lock and limitations

The following hashes were recorded and sent to the generator before the independent score. Each recovered factor pair also matched the generator's commitment before scoring.

| File | SHA-256 |
|---|---|
| blind-public.csv | 8ac5e7ff9e0ed204e8a8e9c0e142f7ab07456e3e63759175648f6fea293e68a7 |
| blind-splits.csv | 14be4cb01104192aeb72431a19f35a215b79d85a394fe0991a6076d9d20b7371 |
| blind-scales.csv | f5a5e5cadd43a160b099a3d72d21d3558d98a0bfe0a349fc57851010ebc19758 |
| blind-extra.csv | 194bd3c4e695bb366586befe96a474652e31b16dae23e0bab6bfa48266b9d35e |
| blind-decisions.csv | d2514d7650d6022421409d7f37f499acf760c92d2bfa507350cfc59b24dee552 |

The experiment is blinded with respect to the hidden factors. The design was not preregistered. The generator and solver used separate agent contexts in the same environment. The generator's aggregate report for unrevealed answers is not a public proof of those labels. The public intervals, the proposed factors, and their hashes can all be checked without the generator. These synthetic keys should never be used for security.
