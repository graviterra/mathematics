# What the factoring investigation found

15 December 2026 · [All 293 notes by topic](NOTE_INDEX.md) · [Experiments](evidence.csv) · [Replay instructions](REPLAY.md)

**The main finding is that a global measurement can isolate one hidden factor when we change which observations we average together.** We have exact formulas for doing this. We still lack a universal classical method to obtain the required measurements from $N$ in time polynomial in its bit length $b$.

## How a hidden component becomes visible

1. **A common witness matters.** In the [triene projection experiment](05-origins.md), every pair of positions allowed every outcome, yet the three together had even parity. The arithmetic counterpart asks whether the *same prime* satisfies several tests.
2. **Primes give coordinates for multiplication.** [Prime exponents](prime-axes.md) turn multiplication into addition. In one natural distance, the integers on shortest paths from 1 to $N$ are exactly its divisors. The quantum examples depend on how the model defines interacting subsystems.
3. **A good prediction can reveal nothing new.** A [measurable correlation](193-external-reference.md) beat chance using only the public total. [Subtracting averages](194-direction-contrast.md) cancels that contribution and, under the stated conditions, effects that omit a coordinate.
4. **An exact difference isolates a group of factors.** Give each prime a vector label over a field of prime size $\ell$ greater than the multiplicities. Let $T$ be the product of all prime powers in $N$ whose prime labels are nonzero and lie on a chosen line. The [restricted average minus the overall average](196-interval-masses.md) is $(1-1/\ell)\log_2 T$. A line with a single prime reveals its entire power.

   **Example.** For $77=7\times11$, label each prime by whether it is a nonsquare modulo 3 and 5. The labels are $(0,1)$ and $(1,0)$. Each test keeps primes whose label has zero dot product with a chosen binary vector, giving $77,7,11,1$. Average their base-two logarithms, then repeat with just $77,7$. The second mean exceeds the first by $\tfrac12\log_2 7$. Doubling the difference and taking a power of two returns 7. The example assumes the four products are available.

5. **Another measurement can break a tie.** For [79,523](202-period-parity.md), the primes 281 and 283 agreed in all 31 tested directions. A collision among roots of a related polynomial exposed 281.

## How little information can suffice

These are reductions. Their cost assumes access to the specified answers.

6. **Two coefficients at a time.** For $C_k=\binom{2^k}{2^{k-1}}$, at most $9b$ [yes/no questions](02-linear-reduction.md) of the form $N\mid C_iC_j$ recover a factor of any product of two distinct odd primes. A related reduction covers [almost all integers](109-almost-all.md). At [976,724,869](07-counterexamples.md) every one of the 465 pairs fails the divisibility test.
7. **A single interference threshold.** Asking whether waves from the square roots of 1 have [combined amplitude above one](49-loudness.md) at selected frequencies suffices for factoring. [Every prime-power component survives](50-individual-frequencies.md) this loss of precision after small primes are removed.
8. **Carries preserve hidden periods.** [Digit parities](45-odd-digits.md) reveal return times. [Gaussian binomial coefficients](206-gaussian-digits.md) encode individual reciprocal-order digits. [Moving interval counts](20-translated-halves.md) retain useful information in their second bit.
9. **Several other measurements suffice.** These include [divisor moments](24-divisor-moments.md), [weighted pair correlations](118-correlation-review.md), [consecutive-sum parities](120-consecutive-parity.md) and [one weighted residue per auxiliary prime](271-cyclic-filter.md).
10. **Small joint tests recover large patterns.** In a [quantum encoding](129-loss-and-deficit.md) inspired by Quinta and André, erasing two qubits leaves a signal proportional to the number of missing prime factors with multiplicity. [Mixed differences](132-deficit-gram.md) give a common multiple of all $p-1$ for squarefree inputs. [Sparse queries](134-signed-readout.md) reconstruct patterns shared by one prime.
11. **Two interval cuts suffice.** Counting numbers that share a factor with $N$, modulo two in specified residue classes, below [two linked endpoints](279-dyadic-prefixes.md) is equivalent to factoring under the staged congruence conditions. [One longer table](290-one-prefix.md) can combine two short readings.
12. **A discarded component was invertible.** Keeping the binary totals in a short interval table [reduced failures from 86 to 3](292-first-endpoint.md) at width eight. Widening as needed through 32 resolved all 286 tested projections. A universal width bound remains open.

## What can be computed directly

13. **Some entire families admit shortcuts.** [Nine divisibility identities](53-square-identities.md) cover repeated factors. A [single comparison with $\sqrt 2$](143-width-square.md) certifies the final coefficient on a limiting 26.72% of independent equal-width prime pairs.
14. **The cofactor carries useful geometry.** Keeping its integer size lets us [decide the coefficient question](157-small-line.md) in polynomial time for two distinct equal-width odd primes when at most $b^K N^{1/6}$ candidate cells remain, for fixed $K$.
15. **Agreement can itself supply a factor.** A [known multiple of $p-1$](186-local-support.md) enables deterministic splitting under the stated assumption about small generators. For $N=pq$ with $p-1\mid q-1$, $N-1$ supplies it. [Earlier squarings](283-shifted-cover.md) can distinguish primes even after a final tie.
16. **Failed relations can be reused.** [Repeated square roots](223-dyadic-saturation.md) expose signs invisible to all original products. The complete calculation is polynomial in the supplied list. [Constructed cases](228-arbitrary-depth.md) require arbitrarily many rounds.
17. **An external reference can expose a sign.** On [one 104-bit input](245-quartic.md), an auxiliary square root of $-1$ distinguished all 1,277 successful relations from 1,295 misses after ordinary Jacobi tests gave no signal.
18. **Finding any relation and finding a short one differ.** For [supplied tables](244-support-size.md), finding a separating combination is polynomial. Deciding whether one uses at most a specified number of entries is NP-complete.
19. **The search can be reduced to a bounded equation.** Each hidden sign choice in the [promised quadratic forms](264-short-branches.md) has one to three primitive solution directions. Finding one efficiently from the visible equation remains open.
20. **Input-only calculations of the averages exist.** Adapting [Harvey's collision method](203-aligned-masses.md) gives $\widetilde O(N^{1/5})$ worst-case cost. Adapting [Mulder and Hittmeir's comparison](293-mean-batches.md) gives $\widetilde O(N^{1/6})$ **mean** cost with one prime fixed and the other uniform among distinct primes of the same width. Both bounds omit polynomial factors in $b$ and the coordinate parameters. Both remain exponential in $b$.

## What the experiments ruled in or out

21. **Structure mattered more than size.** [Blind trials](138-blind-trials.md) split all ten deliberately structured products through 2,400 bits. Only two of thirteen random products split, both 63 bits, using a conventional search.
22. **Short power searches have a specific limit.** [Designed examples](288-square-remainder.md) worked through 518 bits. A related [quadratic search](286-power-obstruction.md) missed all 396 ordinary draws with prime widths of at least 32 bits. The rarity proof covers specified exponent families.
23. **The latest exact checks agreed.** Across [140 generated products](mean-batches.csv) through 72 bits, all 4,340 pairs of averages matched independent prime-based calculations. Five products needed the slower fallback.

**Where this leaves us.** We can often specify exactly what to measure and how to recover factors from it. The unresolved step is computing a sufficient measurement cheaply on every input. The linked notes contain research derivations and finite checks. Formal verification and historical priority remain unestablished.
