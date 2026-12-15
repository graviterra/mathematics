# Can two dyadic central binomial coefficients detect the factors of an integer?

Research record • 15 December 2026 • classical bit complexity

[Brief list of discoveries](DISCOVERIES.md) · [Complete index of all 293 notes](NOTE_INDEX.md)

**Current research target.** Compute a [difference between two arithmetic averages](194-direction-contrast.md) from $N$ in polynomial time in the bit length. [The aligned collision method](203-aligned-masses.md) gives a deterministic direct calculation in $\widetilde O(N^{1/5})$ times polynomial factors, using Harvey's search. It reproduced [434 original masses](aligned-masses.csv) and [310 additional ones](aligned-large.csv), with inputs through 72 bits. The earlier [interval method](196-interval-masses.md) used $\widetilde O(N^{1/4})$ times polynomial factors. Both costs are exponential in the bit length. General factoring algorithms can also supply the averages. The requested polynomial-time algorithm is open.

**Average-case result.** [Counting missed congruences](293-mean-batches.md) gives a deterministic algorithm of mean cost $\widetilde O(N^{1/6})$ for products of two equal-width primes when one is fixed and the other drawn uniformly. It adapts the comparison of Mulder and Hittmeir. The [140-input replay](mean-batches.csv) includes five fallbacks. The mean cost is exponential in the bit length and the universal polynomial-time question remains open.

**What can be recovered from the shortest prefix.** The [binary component](292-first-endpoint.md) is exactly invertible. [Twelve pairs](prefix-collisions.csv) lost information about signed residues but agreed after opposite residues were merged. In a [linear test](prefix-projection.csv) at width eight, retaining the binary component reduced projection failures from 86 to three. All 286 cases passed by width 32 for a target width of four. A general width bound and efficient computation of the counts remain open.

**Shorter observations at deep stages.** [Two odd endpoints](289-short-prefixes.md) give the entire signed squarefree-divisor table, including at composite moduli. [One prefix per modulus](290-one-prefix.md) suffices by selecting multiples. A [second proof using cube roots](291-one-endpoint.md) allows dropping the first endpoint outright for a family of odd moduli. Both linear maps were injective on [all 203 composite moduli tested](prefix-ranks.csv). The generalization to every odd composite remains open. The [reconstruction test](prefix-recovery.csv) finished all 67 constructed inputs and obtained 1,550 exact mean pairs, still using 15,437,304 gcd tests.

**When a power search gives the averages.** [A shifted-prime cover](283-shifted-cover.md) suffices without factoring the differences. [Quadratic exponents](284-quadratic-powers.md), [a small rational number at a full tie](285-full-collision.md) and [a square-root remainder](288-square-remainder.md) solve different promised families. The [992 exact mean pairs](collision-averages.csv) are from 32 constructed inputs through 518 bits. A [counting bound](286-power-obstruction.md) explains why the first search fares poorly on [fresh products](quadratic-comparison.csv). A [resultant](287-extension-orders.md) extends the bound to polynomially growing field degree. The bounds concern specified classes of power tests.

**What changes without changing the answer.** [Signed sums of the consecutive integers](281-signed-sums.md) select a different gcd level when the input contains repeated prime powers. The [replay](signed-prefixes.csv) changed 3,493 intermediate tables with identical prime readings. The [reflection criterion](282-reflection.md) characterizes exactly which multiplicative changes the paired derivative cannot see and gives a constructive description of its range. The sign product is explicit in $N$ but still requires an exponentially long cyclic array in the tested implementation.

**Two dyadic prefixes suffice.** A [binary derivative](276-layer-derivative.md) selects the primes that first differ from a common low-bit pattern. [Ordinary divisor residues](277-residue-layers.md) or an [affine cycle of gcd tests](278-affine-cycle.md) give a deterministic reduction. The latter needs only the parity of [ordinary nonunits below two cutoffs](279-dyadic-prefixes.md) in residue classes of polynomial period. A [smallest-member bound](280-empty-layer.md) certified all 1,843 decisions to skip a level in the [prefix census](certified-prefixes.csv). It recovered 54,498 exact masses on 1,758 inputs. Generating the prefix parities still took 26,477,044 gcd tests in this implementation. Efficient generation from $N$ remains open.

**Parity on the original input.** [Two Jacobi marks](273-two-markers.md) and the ordinary divisors of $N$ suffice for a [randomized reduction with verified answers](274-original-parity.md). The decoder intersects binary subspaces, then reads the same table at a root of unity and at its cube. It handles repeated prime powers. [The direct census](original-parity.csv) checked 27,218 masses on 878 inputs, with divisor generation by scanning through the square root. [The earlier three-mark version](272-binary-moments.md) and [compressed measurements](275-short-projections.md) document the alternatives tested. An efficient evaluator of the marked parity bits from $N$ remains open.

**One scalar per direction.** [The ordinary divisor contrast](270-one-contrast.md) recovers an exact mass from two base-three blocks of a single modular sum. Raising the input to the character order makes complete cycles cancel, including for repeated prime powers. [The composite-order extension](271-cyclic-filter.md) recovers every factor from one filtered sum per auxiliary prime. The family of sums and factoring have deterministic polynomial-time reductions in both directions. A polynomial-time evaluator for the sums remains missing. [The direct census](one-contrast.csv) checked 145,328 masses on 4,688 inputs.

**What survives the choice of sign.** [Integral coordinates](266-branch-coordinates.md) give the exact height minimum in every sign lattice. [The content law](267-content-law.md) identifies the gcd required to change a sign. [Complementary bases](268-complement-bases.md) pair the two orientations of a root class. [Even moments](269-ternary-pairs.md) of unordered coprime factor pairs suffice for recovery, with a linear bound on total precision lost to collisions.

**Reaching the hidden signs.** [Two discriminants](259-paired-axes.md) give a randomized polynomial-time construction of generators that, with high probability, contain every element of two-power order in at least one field. [A conditional rank formula](260-hidden-twists.md) gives the split probability for a relation chosen using only the visible squares. [The restricted test](261-projected-walks.md), [larger controls](262-projected-stress.md) and [full comparison](263-full-walks.md) separate rank, witness selection and actual gcd outcomes.

**One visible equation.** [The bounded quadratic equation](264-short-branches.md) always has a solution on the promised forms. Every hidden sign lattice contains one to three primitive solution rays in the stated range. [A determinant constraint](265-lattice-rigidity.md) shows what any alternate modulus in the same volume proof must encode. Efficiently finding a solution from only the visible form remains open.

**From a split to the averages.** [A worked example](258-decoded-averages.md) gives both means and their contrast for the 987-bit constructed input. The [exact table](decoded-averages.csv) covers 5,952 directions across 192 products with integer checks of every plane identity.

**A square can reveal the exponent that was missed.** [The inversion theorem](255-exponent-decoding.md) gives an exact decomposition of qualifying hits into disjoint neighborhoods in exponent space. A [weighted relation](254-weighted-families.md) guarantees a productive neighborhood. On [four constructed products](weighted-decode.csv) the midpoint search used nine or ten probes apiece, followed by a center check. The largest was 987 bits and had a 205-bit hidden multiplier. The construction promise is essential to the guarantee.

**When a new prime changes the answer.** [Two-dimensional tests](256-coordinate-grid.md) matched all 82,908 addresses. [An exact subgroup count](257-subgroup-criterion.md) explains why two inputs could never split on the original axes with that cutoff and why a root outside an odd-order subgroup can help. Adding the next splitting prime resolved both. This finite check used exhaustive subgroup enumeration for the diagnosis.

**Reassessing the walk.** [Controlled comparisons](250-walk-controls.md) reproduced the 136-bit split with separate hashed exponents. [Eight cancelling triples](251-cancelling-triples.md) explain why the two-value list could never improve under [repeated division of powered relations](252-powered-saturation.md). On [208 smaller lists](253-deeper-splits.md), division added six successes beyond ordinary signs, two without an order multiple from the original signed kernel.

**Three fresh products.** A [fixed three-value test](246-fresh.md) split one of three. A fourth value recovered the 128-bit case. On the 136-bit product, [a concentrated walk](249-concentrated.md) found a 1,273-term witness where the pooled schedule had zero kernel at the same number of positions and values. All [three certificates](pooled-fresh-terms.csv) are available. These additional choices were made after observing failures.

**A limit on random sampling.** [An exact extremal count](247-span-capacity.md) bounds the number of integers that can complete a square dependency at any given rank. [A counting theorem for random forms](248-random-forms.md) extends the obstruction to a fixed number of evaluations per form. It applies when individual classes remain sufficiently diffuse even given the prior history. Consecutive powers of a known class fall outside this hypothesis.

**What survived 90 failed searches.** [Extracting roots from the tables](237-failed-roots.md) and [testing sign disagreement](238-restricted-signs.md) recovered seven of nine previously studied products from [leading coefficients alone](239-pooling.md). [Two or three evaluations per form](240-companions.md) recovered all nine, supplying 279 masses again. For the five largest inputs the minimum numbers of contributing discriminants on these lists were 2, 4, 9, 7 and 10. [All 3,880 witness terms](pooled-terms.csv) are available for direct verification. No polynomial bound on the supply of productive lists has been established.

**A character can read the missing sign.** [The carry identity](241-carry.md) converts an additive character into one binary row. [Ordinary Jacobi](242-public-signs.md) detects all 639 splitting basis vectors of the 120-bit example and none of the 1,277 in the 104-bit example. [An extra negative relation and quartic reciprocity](245-quartic.md) detect all 1,277 on that example.

**Why optimizing the number of contributing sources is a different problem.** [A form of norm two](243-norm-two.md) can encode any supplied modular root with a short power and an unrestricted multiplier. [The bounded-support decision problem](244-support-size.md) is NP-complete even for a constructed family with fixed modulus and identical returned roots. Finding any split in a given list remains a polynomial linear calculation. The complexity result concerns list optimization only.

**A public reference works in both odd residue classes.** [An auxiliary Jacobi character](236-auxiliary-character.md) excludes the one involution that merely returns the known auxiliary prime. Given an order multiple, the result is a divisor or a root of an adjusted target. [Small controls](class-reference-small.csv) checked 4,298 queries. On the [nine stress products](class-reference.csv) 90 of 108 searches failed to obtain that multiple.

**A relation can be reused.** [Reduced powers](229-reduced-powers.md) give a factor or a modular square root when the exponent row increases the signed rank. [A volume bound](230-volume.md) makes the first dependence useful and reduces the squaring count. See the [filtered comparison](231-filtered.md) and the [unfiltered failures](232-unfiltered.md). The first seed alone split 71 of the 104 earlier products. [Reusing its exponent](233-reuse.md) split all 104, supplying the same 3,224 masses. The still missing guarantee is that a polynomial search always finds enough information.

**The 111-bit stress input.** The small-prime filter failed. In [a walk with shared prime support](234-first-relation.md) the first useful relation appeared at step 102,469. A [737-term certificate](class-certificate.csv) and a separate rank calculation check the threshold. [An order audit and a simpler two-stage comparison](235-residual.md) explain why this input was also tractable another way. It was already solved in [the continued fraction test](217-convergents.md). These are new routes on existing controls.

**Repeated square roots can expose hidden signs.** [The saturation calculation](223-dyadic-saturation.md) computes in polynomial time every sign available after any number of admissible halves of a supplied quadratic list. [Two examples](224-hidden-halves.md) split after all original square products fail. [The rational-span criterion](225-rational-lift.md) turns an accessible prime direction into a modular root or a split. [The rank bound](227-saturation-rank.md) guarantees how many blocks become distinguishable. [Constructed examples](228-arbitrary-depth.md) need arbitrarily many passes. The missing step is a polynomial-size supply of sufficiently informative rows from $N$ in general.

**Checking the gains against failures.** [Real and imaginary searches](226-real-prefixes.md) together supplied 3,224 masses on [104 distinct products](saturation-disjoint.csv), each a pair of primes of specified residue types with widths 9 through 33 bits. Only five real searches split earlier due to halving. The twelve-prime box lost all suitable rows on the wider original inputs. On [286 multifactor controls](saturation-multiple.csv) the number of complete partitions rose from 180 to 183.

**What an external reference can see.** [Random Jacobi characters](221-composite-references.md) distinguish all splits of an odd squarefree input up to complement with high probability. The list uses only $N$ and random bits. [Exact enumeration](reference-uniformity.csv) checks the distribution. [An experiment with overlapping references](composite-references.csv) shows why visibility alone does not force a split. [A separate identity](222-detached-references.md) attaches these observations after collecting a quadratic relation. It matched [55 saved-witness labels](detached-references.csv) and [13,160 algebraic controls](detached-controls.csv). It still needs the relation and its square root.

**External references and a rank guarantee.** [One auxiliary prime](218-external-character.md) predicted the quadratic character of the hidden divisor on [8,078 square relations](external-character.csv) before computing convergent numerators modulo the input. A negative character certified 1,888 splits. [Several references](219-reference-matrix.md) give a corrected linear map. Rank $\rho$ guarantees at least $\rho+1$ blocks. On [20 small runs](reference-matrix.csv) all 10,262 predicted labels matched. Independent labels alone resolved 13 runs. Combining the two reference sets and [additional zero-label probes](reference-nullspace.csv) recovered all 310 distinct masses on ten controls. The missing step is a polynomial-size source of sufficiently informative relations for arbitrary inputs.

**Replaying the nine previous stress inputs.** [Continued fractions](217-convergents.md) supplied [explicit witnesses](convergent-witnesses.csv) for all nine, including the 127-bit product. The first [schedule](convergent-search.csv) resolved six. Concentrating the rows resolved two more, and the final input used twice the original budget. [All first triples](convergent-identities.csv) in the nonempty searches were exact quadratic multiplication identities that force a common sign. [The denominator bound](220-denominator-range.md) rules out even a single parity dependency on almost all inputs in a specified range approaching the fourth root, with no restriction on the choice of reduced approximants inside it.

**Two limits on polynomial searches.** [Private primes in a near-square search](215-private-primes.md) rule out any nontrivial square product for almost all inputs throughout a specified range of interval and multiplier sizes. [A separate specialization argument](216-specialization.md) shows why polynomial lists of algebraic expressions in two quadratic families almost always leave only symbolic identities. In a wider family, the primes available on the rational side must divide a fixed resultant. These are limits on particular constructions, with no lower bound on general factoring.

**Recovering every square relation on a fixed grid.** [The gcd calculation](214-square-kernel.md) reproduced [all 744 earlier masses](square-kernel.csv) from the inputs alone. The fresh [fixed-budget test](square-kernel-stress.csv) separated two more products and failed on the next seven. [An independent prime factorization of the candidate values](square-kernel-ranks.csv) confirmed every kernel dimension, including all seven zero kernels.

**Two unit lattices and an exponent search.** [Common polynomials](212-independent-units.md) independently fill both real unit spaces for a constructed family. The missing valuation relation remains a separate condition. [A quadratic search](213-valuation-search.md) produced [14 verified splits on 24 inputs](valuation-search.csv). [Three sets of integer weights](valuation-certificates.csv) allow direct checks without expanding the corresponding algebraic products.

**Readings with all phase information removed.** [Coarse logarithms or a binary Fourier power mask](211-coarse-frequencies.md) suffice to compute the averages. The proof separates cofactor frequencies from higher harmonics, squares away the sign ambiguity, then lifts one polynomial. [The phase-free checks](power-frequencies.csv) reproduced 310 masses and included a wrong polynomial of the correct degree. Four inputs used direct scans. Six larger inputs used simulated readings. The missing step is to obtain these readings efficiently.

**The alternating product.** [A short list of endpoints](209-alternating-masses.md) gives every prime residue block for a given conductor. [A majority comparison on ordinary gcds](210-majority-crossing.md) suffices for deterministic factoring by finding one change, with a margin at a guaranteed witness. [The scan](majority-crossing.csv) checked 12,780,446 positions on 3,030 inputs. Each state is small but the direct traversal is long.

**Exact Gaussian coefficients.** [The first occupied interval](207-first-return.md) determines every later divisibility test. [Regularization at a common period](208-regularized-cycles.md) recovers full coefficient values as well in square-root work in the shortest odd order, times polynomial and logarithmic factors. [All 10,491 raw values](regularized-raw.csv) agreed with full doubling. [Higher powers](regularized-lifts.csv) show why the extra precision matters.

**Returning to the central coefficient.** [A central Gaussian binomial coefficient](206-gaussian-digits.md) reads one binary digit of the reciprocal of a hidden multiplicative order. A stopping rule keeps every call in the valid range. [All 10,491 tested coefficients](gaussian-digits.csv) agreed with direct local orders. [A carry from complete sums](205-period-digits.md) reads related digits without coefficient extraction. [Two perturbed geometric products](204-lifted-positions.md) recover simultaneous local indices with one integer and lattice reduction. Computing the sums or products fast enough is still the issue.

**A separation beyond the averages.** At $79523$ the two primes have identical incidence in all 31 directions. [A discriminant gcd](202-period-parity.md) separates them using a collision among reduced conjugates. A corrected one-bit test agreed with [all 496 small decisions](period-parity.csv), including 83 that raw parity missed. [All 155 fixed discriminant gcds](fixed-discriminants.csv) missed the ordinary large controls for a proved size reason. The corrected calculation still requires the parity of a complete sum when the gcd is one.

**Two independent checks.** [Two measurements on coprime triples](198-unitary-moments.md) and [a parity-only calculation](200-unitary-parity.md) independently reproduced the 434 answers. [Mixed floor parities](199-mixed-floor-parities.md) retain exact hits even when the squarefree divisors cease to be sparse. [The slope of an avoidance count](201-avoidance-slope.md) gives the whole product by a gcd, with [248 directly checked directions](avoidance-grid.csv). The sums remain expensive.

**Two observations about the measurement.** [The affine construction](195-affine-mass.md) changes which primes create a long orbit. It gives a global period comparison and a second moment of gcds. The [six moment calculations](affine-masses.csv) still used full enumeration. [The modular-power bound](197-power-probes.md) explains why a large family of attempts to jump to a root fails on almost all balanced pairs. [All 59,520 such probes](mass-power-tests.csv) missed on the five ordinary U products.

**How the measurement is used.** In suitable coordinates the contrast equals a known multiple of the logarithm of one hidden prime power, or zero. Coarse additive accuracy would suffice. The comparison cancels every additive contribution depending on just the public sum or missing a coordinate. [The earlier five simulations](direction-contrast.csv) recovered all rows with the true signal injected.

**Two ways of reducing the problem.** [The period gap](192-period-gap.md) makes a coarse comparison of the shortest local period sufficient, subject to the prime supply in note 191. [Nine decoding tests](kernel-decoder.csv) used answers supplied by known factorizations. [Six local period calculations](gap-periods.csv) show the problem with substituting the global period. [The external reference investigation](193-external-reference.md) proves recovery with related auxiliary products and gives limits on manufacturing those products. It includes [two lattice recoveries](external-reference.csv) and [an exact public correlation control](reference-bias.csv).

**Growing cyclotomic index.** [The projected comparison](191-cyclotomic-growth.md) gives a conditional split with an absolute polynomial exponent when $\Phi_m(p)$ divides a supplied exponent, even for $m$ growing polynomially with input length. The short experiment split [17 deliberately selected inputs](cyclotomic-growth.csv) and missed [all 85 ordinary probes](cyclotomic-controls.csv). The general construction uses the stated prime-ideal estimate and is far more expensive.

**Earlier measurement target.** [A sparse return test](190-sparse-returns.md) would suffice for complete factorization with inverse-polynomial predictive advantage, including the case of equal ordinary orders. The version allowing shifted targets is a reduction without a Riemann hypothesis. [Three simulated score calculations](sparse-return-scores.csv) check the local decoder. The required predictor remains open.

**Progression family.** [The small-generator argument](186-local-support.md) gives a deterministic polynomial split when $p-1$ divides a supplied positive exponent, using the stated Dirichlet result. Taking $N-1$ covers every case of [the earlier progression problem](162-linked-characters.md), including the 70 inert controls. The argument bypasses the growing exponent in the earlier reconstruction. The note identifies the classical splitting precedent, the analytic input and the external formal verification reports. [24,570 tests](local-support.csv) check exact recovery separately from the proof.

**Higher shifts.** [Ray class generators and conjugate ratios](189-higher-plus.md) give a proposed deterministic polynomial split from any known multiple of $p^k+1$ at fixed $k$, with the indicated extended Riemann hypothesis input. [Twelve selected products](higher-plus.csv) split directly and [a finite rank check](pairwise-halving.csv) shows why pairs of generators matter. These tests do not implement the full enumeration.

**Missing measurements.** [One list of residues](187-return-grid.md) realizes all the target periods simultaneously on most positions. [The computations](return-grid.csv) use reference factors to audit the periods. [A counting theorem](188-polynomial-periods.md) excludes a large class of formulas, including polynomials in the input and its rounded square root, on almost all balanced prime pairs. [Eleven finite misses](polynomial-misses.csv) illustrate the limit. Universal polynomial-time factorization and the original coefficient decision remain unresolved.

**Earlier routes.** The [integer square root](166-square-readings.md) gives deterministic polynomial time on the progression family when the squarefree part of the multiplier is polynomially bounded in the input length, regardless of the multiplier's size. [Shifted divisibility](167-shifted-measurements.md) gives another public test for general inputs, with a proof of its coverage limits.

**Earlier elliptic approach.** [Measuring two coordinates of Frobenius](184-cm-directions.md) and [constructing the curve from the readings](185-plane-recovery.md) give a proposed deterministic polynomial bound for the progression problem when the smaller prime splits in one of nine fixed imaginary quadratic fields. The theorem also covers arbitrary cofactors with the stated public exponent hypothesis. The [168 local tests](cm-directions.csv) and [four reconstructions from supplied groups](plane-recovery.csv) test separate stages. Simultaneous inertness limits this approach.

**Widths above 256 bits.** [The width tests](183-width-tests.md) distinguish the prime sizes from the product size. A standard PARI routine factored ordinary synthetic products of 258 and 268 bits. The fixed elliptic measurements split all six selected products through 1,025 bits, including two 513-bit primes in the largest, and missed all five ordinary controls.

**Trace-one family.** [A first derivative on an elliptic curve](178-infinitesimal-test.md) distinguishes local torsion after an ordinary zero test ties. [A trace equation and a Sidon bound](179-trace-sidon.md) give a proposed deterministic polynomial-time proper split if any prime factor satisfies $4p-1=Dy^2$ for $D=11,19,43,67,163$. The cofactor is unrestricted. The proof uses a different measurement from the progression method. The [nine ties](tangent-ties.csv), [local fields and lifts](tangent-lifts.csv) and [orbit counts](trace-orbits.csv) test individual steps. [Six composite inputs](182-cubic-ties.md) were split directly in a cubic algebra after ten scalar probes tied on each. The complete torsion algorithm has not been implemented. [Three poles](180-three-poles.md) and [correlated ranks](181-correlated-ranks.md) give converse bounds for restricted models of the earlier measurements, including a counterexample to dropping the balance condition.

**Earlier product results.** [Rational approximations](175-rational-readings.md) give two congruences from a single fraction near $2\sqrt N$. The denominator can be exponentially large in the input length. [Shifted products](176-shifted-products.md) give a second recovery when $(P-1)(Q-1)$ has polynomially bounded squarefree part and either $Q/P$ is polynomially bounded or $\gcd(P-1,Q-1)$ reaches $N^{(\sqrt5-1)/4}$ up to a polynomial factor. [Perturbed products](177-perturbed-products.md) handle a growing error under separate gcd and size conditions. The [rational](ratio-polynomials.csv), [exact](product-recovery.csv) and [perturbed](perturbed-polynomials.csv) computations recovered the factors of 28 constructed products, including cases where both shifted quotients retained primes above $b^2$. These are deterministic polynomial bounds on restricted families. The first note gives a density limitation for its measurement.

**Exponent descent.** [Lowering the exponent](171-effective-exponents.md) removes the large factored part of a public multiple from the root count, or splits the input. [The two-sided calculation](172-two-sided.md) gives a deterministic polynomial split from $N=pq$ for a family where neither $p-1$ nor $q-1$ need divide the other. Write $p-1=us$ and $q-1=ut$ using their gcd $u$. One example of the promise is squarefree $st$ supported on primes $r\le b^C$ with squarefree odd part of $r-1$. [Calibrated character tests and quadratic interpolation](173-calibrated-layers.md) allow arbitrary powers of two in $r-1$, as well as further bounded or calibrated exceptions. A reading that one of the primes equals 1 modulo $r$ can be useful even if the identity of the prime is discarded. The [layer checks](calibrated-layers.csv) and [quadratic certificates](quadratic-shifts.csv) test separate stages.

**Arbitrary cofactors.** [The cancellation identity](174-one-sided.md) holds for every composite, including prime powers. At least one smooth shifted quotient forces ordinary exponent descent to split or to reach multiplier 1. A further theorem gives a polynomial split with a smoothness condition on one side and an explicit size condition, even if the cofactor is composite. [The census](joint-denominators.csv) includes 82,016 odd composites. The identity is unconditional. The sufficient conditions for recovery remain restrictive.

**Earlier obstruction.** [Joint order decoding](169-order-decoding.md) keeps several residues at each conductor in a single polynomial-time search. [The moment calculation](170-orientation-moments.md) explains the growing exponent when the only information available is the linked directions. For full orders and a linear target, even weighted predictions can require $b^{(1/\log 2-o(1))\log\log b}$ separate profiles in that model. The calculation also gives a constructive choice of how much of the shared exponent to guess. [The joint square-root bound](168-joint-readings.md) covers another restricted model of combining measurements.

**The universal classical polynomial-time decision algorithm remains open.** For distinct equal-width odd primes the [cofactor construction](150-cofactor-boxes.md) and [integer plane argument](157-small-line.md) give a polynomial-time answer when at most $b^K N^{1/6}$ candidates survive, for every fixed $K$. The [all-level interval calculation](151-unequal-phases.md) handles arbitrary widths in its continuous model. Dense mixed cases still need an integer decision.

For $b=\operatorname{bitlength}(N)$, define

$$
 C_k=\binom{2^k}{2^{k-1}}=[X^0](X+X^{-1})^{2^k}.
$$

Given only $N$ and $1\le i,j\le b$, determine whether $C_iC_j$ vanishes modulo $N$. The goal is a uniform classical algorithm using polynomially many bit operations in $b$ without expanding $C_i$ or $C_j$.

## Principal results

* **A shared exponent recovers a hidden prime.** For $N=pq$, $p<q$ and $p-1\mid q-1$, the [linked character calculation](162-linked-characters.md) gives all answers deterministically in $b^{O(\log\log b)}$ bit time from $N$ alone. It also gives a split for general composites supplied with $E$ satisfying $p-1\mid E$ and $E+1\le p^D$ at one proper prime divisor for fixed $D$. The [shorter residue and lattice proof](163-scalar-lift.md) gives polynomial time in a worst-case progression range where $t=(q-1)/(p-1)$ may grow faster than every fixed power of $b$. The full progression time exponent is still unbounded.
* **Reversing a divisor equation exchanges two orders.** [Note 164](164-odd-degree.md) uses the imbalance at odd degree to recover a balanced prime factor from an equation in sufficiently small unknown integers. [Note 165](165-quartic-poles.md) gets such a degree from two derivative readings on every smooth quartic in the critical cofactor calculation. A simple line intersection off the second line gives degree one even on a singular quartic. Some cubic and singular quartic cases remain before the $1/6$ exponent can be raised by this argument.
* **One modular power can certify a split across several orbits.** [A single Gauss period](161-single-period.md) supplies all its conjugates. Holding each orbit's product length fixed limits the possibilities in every finite field component. The single test sufficed in 48 checks on 28 constructed products, including eight with two or three orbits. It requires a suitable exponent, prime residues and a count inequality.
* **Separating two prime actions at growing degree.** [Small algebraic integers with separate evaluations](158-growing-periods.md) extend the progression test from fixed index to every polynomially bounded prime index. For a general modulus this gives a split when a power fixes the base field at one prime and the other prime acts transitively in a suitable quotient, subject to an exponent bound. [The simultaneous failure bound](160-period-excess.md) limits the combined cost of the exceptional orders where a simpler test can miss.
* **A checkable certificate in a dense band.** At order 131 the [finite construction](159-finite-periods.md) gives 1,600 elements and proves that one must separate the primes under explicit conditions. Twenty designed products split on the first element. In 60 matched controls missing one or both conditions, the same element gave no splits. The input family supplies an easy exponent and has a separate quadratic solution. The experiments do not show how to supply that exponent for ordinary inputs.
* **A direct integer decision in the sparse case.** [The cofactor construction](150-cofactor-boxes.md) applies parity tests and square cuts before checking which cofactor divides the input. The algorithm needs neither the candidate count nor a list. The successive sufficient count exponents [1/19](150-cofactor-boxes.md), [1/10](152-curve-volume.md), [9/70](153-powered-curve.md), [7/48](155-growing-projection.md) and [1/6](157-small-line.md) covered 6,798, 12,347, 18,072, 23,416 and 32,687 of 1,803,910 mixed small queries at their bare thresholds. These counts measure the size conditions alone.
* **Why keeping the integer cofactor helps.** Its linear form stays bounded by a constant times $\sqrt N$ on a whole slice. In its [integer kernel](157-small-line.md) a short direction lets us differentiate while retaining divisibility. Restricting to the plane gives a second inequality. Together these remove the smooth cubic obstacle in this application. For arbitrary affine forms [a matrix derivative](154-line-derivative.md) and [a volume argument](155-growing-projection.md) give the $7/48$ bound. A [rational slope argument](156-rational-slope.md) separately handles higher-degree curves at order one.
* **When a curve is useful.** A curve containing the tested line modulo the input has a large coefficient or gives a second equation. On a smooth cubic a determinant is divisible by the square of the input. At a repeated line the derivatives give integer equations. This yields a deterministic affine split under $(2^{32}H_1H_2)^{70}\le N^9$ with a proper gcd at least $\sqrt{N/2}$. The [dense-band test](threshold-blocks.csv) split 28 structured examples and none of 14 controls.
* **One small representation suffices for a split.** [The proof in fixed dimension](147-quotient-cuts.md) uses a polynomial value with a large proper gcd. It branches on products that vanish and uses a rank certificate for the other cases. [The explicit two-variable proof](148-two-coordinates.md) allows equal coordinate bounds $H$ satisfying $2^{120}H^{29}\le N$ for affine forms with gcd at least $\sqrt{N/2}$. Fourteen constructed quartic trials met the bound and gave verified splits.
* **Beyond the original intervals.** [Checking three factor windows](149-width-windows.md) certified 51,509 additional answers in the endpoint comparison. For [arbitrary prime widths](151-unequal-phases.md) the all-level test needs at most two binary branching steps on any path inside a refined interval, regardless of the number of powers of the smaller prime.

* **What ordinary primes reveal.** A [single comparison with $\sqrt2$](143-width-square.md) certifies every query involving the last coefficient on a limiting 26.72% of independent equal-width prime pairs. The limiting fraction where the last coefficient alone actually succeeds is 77.91%. Three of eleven still-hidden ordinary test products pass the comparison.
* **An exact test without enumerating the cells.** [The product set of odd intervals](146-odd-cells.md) has just one internal gap when there are at least two intervals. A binary mask tests the opposite outcome. Together these settle both kinds of forced decisions in the real model, with 48,983 successful boundary and interior comparisons.
* **Which bits can certify an answer.** [Rescaling prime-pair counts](145-prime-transport.md) preserves every fixed product frequency to a controlled error. The [bit certificate argument](144-product-conditioning.md) and [stronger prefix consequence](146-odd-cells.md) show that for almost every independent equal-width pair, $O(\log w)$ leading digits suffice simultaneously for every answer certified by any $c\sqrt w/\log w$ selected digits, for sufficiently small $c$. The claim concerns zero-error certification under the equal-width promise.

* **Recovering just the sum.** [Reducing coefficients before evaluation](141-critical-sum.md) removes the need for the square root to be near a grid point. A divisibility argument makes the factor sum a critical value even when some coordinates can still vary. [Removing one equation](142-grid-decisions.md) in six cases gave curves of possible sums. Imposing the derivative condition recovered a cubic with one integer root in each case.
* **Direct tests away from powers of two.** The [index-selected calculation](142-grid-decisions.md) split 46 of 68 constructed products with two choices of search strategy. On 26 other cases with displaced centers and odd spacings it split 18. Five of the 94 products met all scale inequalities of the proof. The shorter numerical routine gives no negative conclusion on a miss.

* **An explicit bound for two growing carries.** [Differentiating the factorization](140-tangent-carries.md) shows that a small integer direction preserving the equations would have to vanish. This gives a displacement exponent of $67/198$ in the product scale for the stated family. Combined numerical searches split 97 of 112 new stress cases outside the theorem's bound.
* **Where the known bits occur.** In the [gap comparison](139-gap-cost.md), storing the nearest quotient and signed residual at the best binary cut used 32.5–43.4% of the reference width in the structured groups and 68.8–99.0% in the random group, before overhead. Counting gives an exponentially small frequency of half-width descriptions among independent equal-width primes.

* **An ambiguous parameter family can still determine a prime.** [The product identity](136-small-coordinates.md) turns one coordinate into an invertible function on two algebraic sets. Rosenlicht's theorem separates the variables. A gcd with the constant term of a minimal polynomial then identifies a prime under a fixed-dimensional height bound.
* **Two free carries.** [The near-square application](137-two-free-carries.md) extends a direct decision theorem past the exponent $1/3$ in the product scale by an unspecified positive constant on a particular family. A separate nine-dimensional shortcut recovered a 72-bit product carry and a 56-bit combined carry in a fresh constructed example.
* **Blind benchmark.** [The independent generator](138-blind-trials.md) withheld the factors of 23 disposable products. Ten deliberately structured products split. Only two of 13 ordinary random products split, both 63 bits and both by a larger conventional multiplier search. The direct width test made 39 correct decisions and abstained on 318. Eleven random pairs remain hidden.

* **One prime matching a mixed pattern.** [Three choices of decoding gate](134-signed-readout.md) allow each flag to require zero, require one or impose no condition. At most $1+\lfloor\log_2\omega(N)\rfloor$ specified positions per existence query suffice. The decoder factored 27,139 inputs with simulated answers. The 999-bit example used at most five specified positions.
* **Exact counts without a change of gates.** [Adaptive prefix interpolation](133-sparse-loss.md) recovers all threshold words in at most $b\Omega(N)$ queries on one bank. No query needs more than $1+\lfloor\log_2\Omega(N)\rfloor$ losses. Exactly 300 of 26,226 small odd composites used a third loss. The cost of learning the exact counts remains unresolved.
* **An exponent from correlations.** [A sum of mixed differences](132-deficit-gram.md) recovers a common multiple of every $p-1$ for squarefree inputs, without assuming independent signatures. [For repeated primes](135-mixed-span.md) a precise subspace condition and a lattice construction suffice. All 172 rank-deficient instances in the short scan of 4,663 mixed inputs retained every target vector.

* **Two losses count every missing prime power.** The [link construction](129-loss-and-deficit.md) adapts Quinta and André's hypergraph idea. Removing two flags gives an output contrast proportional to $\Omega(N/\gcd(N,C_iC_j))$. Direct sampling of the decoded pair incurs exponential cost at unit deficit. All 503,804 decisions in the finite arithmetic census matched.
* **Grid selection from an arbitrary square root.** [Rounding Taylor coefficients backwards](130-tuned-grids.md) gives a deterministic narrow-peak test on semiprimes with half-gap at most $P^{1-1/(2k+2)}$ for any fixed $k$, $P=\lfloor\sqrt M\rfloor$. A short congruence and an irreducible quadratic recover aligned factors. The gap requirement remains restrictive even after allowing all polynomially bounded multipliers. [A wider tolerance](131-wide-peaks.md) is possible under a separate public proximity condition.

* **Prime diffraction.** [The two-site intensity](127-prime-diffraction.md) admits an exact narrow-peak test on the cubic family from the product alone. A third harmonic split nine deliberately constructed misses and 26 of 4,839 misses on fresh data. Half-intensity tests at every dyadic period would suffice for general semiprimes.
* **Why three-prime rows disappear.** [Disjoint private bits](128-private-columns.md) explain the collapse to two possible rows. A product bound limits the branching to twelve choices at a time. The guarantee is conditional on the decision oracle and a bound on the number of private ones. Two of 399 matched 15-bit failures required four edits in the full-word decoder.

* **A cubic from two hidden quotients.** For $M=pq$ near $P^2$, $P=2^a$, and $2^i=P^2/U$ with dyadic $U$, [equal quotient bits](122-paired-cubic.md) put both primes near multiples of $U$. Two bounded remainders then give a cubic for $p+q-2P$. The census split all 443 agreements in 27,291 cases. Eleven examples show why the public bound on $M$ cannot replace the individual factor bounds.
* **An unknown carry with exponentially many possibilities.** Under the bounds in [note 123](123-carry-curve.md), a weighted lattice gives a second polynomial independent of the first. This covers gaps of order $M^{1/3}$ for specified $P,U$. A six-dimensional certificate recovered a constructed pair with a product carry of 715,827,882. Two separate prime examples gave direct positive decisions at consecutive indices on squared moduli.
* **What the failures share.** [The grid theorem](126-gap-grid.md) classifies every split and miss of the bounded cubic on the specified semiprimes. For fixed width the split sets are nested, so trying coarser dyadic grids cannot repair a miss. Two finer steps raised the split count on 5,280 fresh examples from 441 to 1,417.
* **Missing opposite ends.** For $M=2^{i+1}-w$ odd with $0<(2w)^K<M$, $K\ge2$ and at most $K$ primes counted with multiplicity, [the largest prime](124-capacity.md) forces $M^{2K-1}\nmid C_i C_{i+2}$. All 2,783 eligible cases in the census agreed.
* **Independent binary sections.** Every finite collection of distinct odd sections of the [consecutive-sum parity](125-independent-sections.md) has full linear rank even after arbitrary finite prefixes are removed. This rules out a fixed finite-state evaluator for that auxiliary bit.

* **Three forced misses.** Under $N=pq$, $p<q$, $R=2^g\in\{2,4,8\}$, $Rq<(R+1)p$, $N=(R+1)2^i+\delta$, $0<R\delta<\sqrt{RN/(R+1)}$ and $\delta\equiv2\bmod R+1$, [the two coefficients](119-rational-decisions.md) cover the same single prime. A classification establishes exactly which ideal residue models have a constant decision. A test with signed corrections and second powers also decides some inputs outside these families.
* **From consecutive sums to all factors.** For odd $n$ ask whether the number of representations as an even number of consecutive positive integers is odd. [Two such parities](120-consecutive-parity.md) recover a difference of divisor counts at two scales. Pairing divisor logarithms on a circle then supplies a randomized polynomial-time reduction of full factorization, including the case where the count below the square root is even. The second bit of a central coefficient in a polynomial of Kassel and Reutenauer also suffices.
* **Decoding through cancellation.** [The concavity argument](121-divisor-hull.md) recovers factors using parity even when large parts of the measured distributions cancel. A deterministic first-interval method handles all semiprimes. A second method allows a growing number $f$ of factors, with multiplicities, in $[X,(1+1/f)X]$. When $f$ is fixed any fixed ratio is allowed. The tests supplied the parity by enumeration.
* **Reconstructing with pairs.** [The original research library review](118-correlation-review.md) covers 88 standalone notes. Weighted pair correlations of the binary digits of proper divisors suffice to recover every factor with polynomial overhead. The only unresolved equal-list case after the gcds has two reversed primes, recovered by a quadratic. All 49,999 odd inputs from 3 through 99,999 passed with the sums supplied by enumeration. Efficient evaluation remains open.
* **When all small matrices agree.** For infinitely many $b$-bit inputs, [two positive symmetric rows](117-matrix-ambiguity.md) with opposite central decisions agree on all matrix evaluations through dimension asymptotic to $b/(\log_2 b)^2$, short wrapped sums and higher modular binomial recurrences. One row is the actual binomial power. The other shows the insufficiency of those conditions in the larger model.
* **What power tests can expose.** [The profile count](113-order-profiles.md) bounds the entire product of unresolved equal-profile blocks. On $N=pq$ with $p-1\mid q-1$ and $p<q$, $E=N-1$ suffices on a relative density-one subset of this family. [Extension degrees](114-extension-degrees.md) give a different sufficient test. For this progression family [fixed-index subgroups](115-period-classes.md) reveal membership at the hidden prime or yield a proper factor. Paired characters recover their common direction.
* **A restriction on finding a usable exponent.** On boxes with both factors at least a fixed positive power of their product scale $Z$, [rounded polynomials of fixed degree](116-exponent-limits.md) from polynomial-size lists have a common divisor of size $Z^\theta$ or more with $p^h-1$ on only $O(Z^{1-\delta})$ pairs, for fixed $\theta>0$ and some $\delta>0$, even allowing polynomially growing $h$. The formula and coefficient bounds are essential.
* **From two coefficients to almost all factorizations.** After trial division through $b^2$, [one row](109-almost-all.md) isolates the largest prime in every remaining composite subproduct for a set of inputs of natural density one. The proof uses [uniform prime averages](108-prime-averages.md) with a growing block of reciprocal powers. The exceptional set is allowed to contain hard inputs. No independent distribution of digits is assumed.
* **The first unpaid power.** [Changing the exponent of the modulus](110-lifted-rows.md) recovers a prime whenever one valuation is exactly one short and the others suffice. The criterion succeeded through index $2b$ on all 208,293 relevant odd integers through 500,000. The conjectured cutoff fails at $3^{17}\cdot5$, where the first qualifying index is 104 for a 30-bit input.
* **When all small bases agree.** With a public exponent $MR$ having smooth part $M$, the [order argument](111-order-agreement.md) splits distinct odd semiprimes when the tested bases are annihilated at one prime and $R\gcd(R,N-1)\le N^{2-\epsilon}$ for fixed positive $\epsilon$. The [quadratic version](112-quadratic-orders.md) can replace $N-1$ by $N+1$ in that gcd under the specified sign and order hypotheses. In both cases the large part $R$ may be unfactored.
* **The first dependence of binomial functions.** On $xy=H$ at $p^e\parallel H$, [the first degree](106-index-carries.md) is $p^{h+1}-1$ for $e=2h+1$ and $(\lfloor p/2\rfloor+1)p^h-1$ for $e=2h$. At $H=N$, knowing the first failure over the primes of $N$ gives a proper divisor by one gcd whenever at least two distinct primes occur. At $H=N^{2b+2}$ the dyadic ratios of public determinants give the exact local valuations needed in the question. The matrices can be exponentially large.
* **A direct search with one shift relation.** For $p=du^2+a$, $q=dv^2+c$, $N=pq$, [the cancellation](107-shifted-squares.md) gives a polynomial-time split when $|a|+|c|+d(v-u)^2\le b^K\sqrt{d\sqrt N}$ for fixed $K$ and polynomial lists cover $d$ and either $a+c$ or $c-a$. Two fixed choices split 26 constructed semiprimes through 258 bits. All 479,607 ordered coefficient decisions agreed with independent carry counts.
* **A matched threshold for local interpolation.** For candidate factors in $[X,2X]$ the relevant quantity is $\log X\log(N/X)/\log N$. [Prime-power residue trees](104-residue-trees.md) supply a computable score sufficient up to $O(\log b)$ and [the converse](105-local-converse.md) requires the same score for any locally integral rational function of polynomial degree small on an inverse-polynomial proportion. [The square-sieve audit](103-square-sieve.md) identifies an omitted interval in the application of a published preprint's counting bound. Square filtering alone allows every local unit in the factor coordinate.
* **Two small carries and a direct gcd.** [The signed-residue method](97-signed-suffixes.md) removes the recursive decomposition of a smaller product. It split 7,459 of 50,752 census and sampled inputs in at most 96 trials each, plus all 15 nonbase constructed examples up to 462 bits. All 3,868,208 ordered coefficient decisions on successful records agreed with independent base-prime carry counts. The converse for the square test bounds coverage of the whole search rectangle even with arbitrary binary cutoffs.
* **Prefix parity on a fixed grid.** [Two carry bits](96-block-carries.md) recover a sum or difference. [One prefix parity](98-carry-lift.md) suffices per digit after choosing a multiplier. At a single fixed denominator even the odd numerators suffice by [two Fourier coefficients](99-carry-frequencies.md). Direct scans used for small tests have exponential worst-case cost.
* **Weak predictions and their information requirements.** [The prediction reduction](100-prefix-prediction.md) tolerates adversarial errors at polynomial-size primes, with an additive-order filter for general inputs. [Scoring every local candidate](101-weighted-prefix.md) reduces the total bit length of the auxiliary prime product to $O(b B^2\log^4(2B))$ at correlation $1/B$. Twelve noisy simulations recovered the factor. In [the shared-message model](102-local-information.md), constant advantage requires at least $b/2-o(b)$ shared bits on some balanced inputs. This concerns a restricted information model only.
* **Direct polynomial-time decisions from a restriction on the factor difference.** For distinct odd primes $p,q$ with $N=pq$, [the square search](94-odd-gap.md) covers $|\operatorname{odd}(p-q)|\le b^K N^{1/4}$ for every fixed $K$. It split all 854 guaranteed cases in a census of 18,181 inputs and 165 others. [The progression search](95-gap-progressions.md) permits unknown middle digits with a controllable loss at singular square roots. It split 18 additional constructed inputs using the product alone. The list-size bound there concerns only guarantees through the specified progressions.
* **All blocks from linearly many count bits.** Over the same odd input ring, [short quadratic systems](91-binary-counts.md) yield a count whose two-adic valuation cuts off exactly at a selected binary residue. [The linear product](92-linear-counts.md) also suffices, with more tests. On distinct odd semiprimes, [one path](93-binomial-lifts.md) uses at most $\lceil b/4\rceil-1$ divisibility tests on counts of solutions to $N^2\mid x\binom{x}{k+1}$, always with $k+1$ below both primes. The counts are auxiliary problems. The tested direct generators are exponential in $b$.
* **An improved deterministic reduction to abundance.** For $w$ maximal with $(w+1)!\le N$, approximations to $\sigma(N^j)/N^j$ for $6\le j\le4w+4$ with absolute error $2^{-10b-12}$ suffice. [The logarithmic proof](87-log-powers.md) and [the rational proof](89-ratio-powers.md) both work with repeated primes. [The decision version](88-abundance.md) uses $O(b^2/\log(b+1))$ adaptive abundance queries of $O(b^2)$ bits each, improving the deterministic bounds of [Shunia, Corollary 5.1](https://arxiv.org/pdf/2611.34242#page=14) in this derivation. No historical priority or independent validation is claimed. The six decision simulations used supplied factors for the answers.
* **A stable comparison for the least prime or prime power.** A [Hankel matrix test](86-positive-moments.md) needs only linear absolute precision in bits and tolerates extra positive terms beyond a known relative scale. Direct gcd scans followed by this decoder gave 274,430 correct original gcds through 4095. [A geometric application](90-sphere-moments.md) gives an equivalence with rounded sphere counts on direct sums of the $E_8$ lattice, with one common squared radius.
* **A different binomial zero test.** [Summing the gcd over the upper argument](84-binomial-windows.md) gives a polynomial in the lower argument up to the least prime factor, with an exact first failure on composites. [The zeros modulo small primes](85-window-zeros.md) determine every prime and multiplicity, even when labels can merge or disappear in some fields. The scan for these zeros remains exponential.
* **Recovering the correction from the answer.** For squarefree $N$ with at most $w\ge2$ prime factors, all greater than $2w-1$, [a successive lift](83-quadratic-lift.md) recovers the factorization from one weighted combination of $\max(1,w-2)$ quadratic sums modulo $N^{w-1}$. Up to three primes need only one sum modulo $N^2$. The 503 tests included a five-prime example. All sums used a direct scan.
* **Exact gcd from two alternating sums.** [A rational expression](78-valuation-sum.md) gives the normalized integer valuation simultaneously modulo all remaining primes. Grouping the answers recovers the gcd even inside repeated prime powers. All 274,430 small gcd comparisons passed. [A sharp degree theorem](79-endpoint-degree.md) shows that a rational formula for the central-binomial valuation on a full grid of length $p^h$ needs degree $(p^h-1)/2$ for odd $p$ and $1\le h<p$. Dyadic-only evaluations remain outside that bound.
* **Two tests on one fixed quadratic function.** [Dyadic alternating sums of $N/(N+x^2)$](80-quadratic-prefix.md) recover the prime factorization by two numerator gcds per row through the first split on each odd nonsquare. A polynomial-time real approximation can lose the entire signal even at 4,096 bits of absolute accuracy.
* **Complete sums and repeated factors.** [One residue](81-complete-kernel.md) encodes every prime by exact integer moments. [An alternative calculation](82-small-degrees.md) requires only degree $O(\log b)$ to find a proper factor whenever a repeated prime remains, then degree two on squarefree inputs. All 7,992 applicable valuation checks and 354 quadratic interpolations passed. Generating the modular sums efficiently is unresolved.

* **The exact cost of one grouped zero bit.** In the same remainder model, [the extension to every odd input](77-first-band-cost.md) gives a worst-case cost equal to the greatest of $\min(s+1,(N/s-1)/2)$ over primes $s$ in the requested part of the first interval dividing $N$. The least of those costs certifies a positive contribution on the actual row. For three or more prime factors counted with multiplicity each cost simplifies to $s+1$. All 340 odd composites through 1023 passed the specified checks.
* **A sparse prefix and a sharp measurement bound.** For $K$ less than twice the least prime divisor, the positive-degree prefix of $(1+X)^N$ modulo $N$ through $K$ is exactly $\sum_{p\mid N,\ p\le K}(N/p)X^p$. [The rank calculation](76-prefix-rank.md) gives a sharp cost of $\min(p+1,(q-1)/2)$ on $N=pq$, $5\le p<q$, for recovering the first coefficient from arbitrary remainder probes on symmetric rows with fixed endpoints and zero derivative. It also applies to evaluations in finite free algebras. The bound allows stronger algorithms exploiting the actual powering circuit. All 726 rank comparisons passed.
* **Two ways to separate simultaneous crossings.** [A single dyadic lower index](75-babbage-recovery.md) gives one-bit tests for all small residue classes. A separate fixed batch of unshifted Babbage residues recovers every factor using ordinary integer power sums. The checks recovered 88 first-interval primes over 21 inputs in the first experiment and all factors of 22 inputs in the second.
* **Two questions from Sondow's paper.** [The first-failure formula](73-babbage-window.md) contains both the least-prime test and Meštrović's two-parameter theorem. It excludes every prime-power divisor in Problem 2. [The period and binary lifting calculation](74-babbage-classes.md) rules out six and gives an existence criterion for all indices $2^f p$ with $p>2^f$ prime and $f\ge1$. The proofs concern the questions as printed. Historical priority is unverified.
* **One modular residue recovers every prime power.** In the Laurent ring modulo $N^{2w}$, with $w$ an upper bound on the number of distinct primes, take the coefficient of $Y^{-1}$ in $(1+Y)^{N-1}/((1+Y)^N-1)$. [The power-sum identity](71-local-residue.md) recovers all full prime-power blocks. The same residue is obtained from one entry of a rational matrix. Exact matrix tests passed on 34 inputs and 8,190 reconstructions passed with the residue supplied separately.
* **One bit detects the first weighted prime.** On the cycle of odd length $N$ with shift $C$, divisibility of $\det(NI+(I-C)^L)$ by $N^{L+1}$ holds for positive odd $L$ exactly below $\min_{p^e\parallel N}e(p-1)$. [The trace version](72-cycle-threshold.md) uses a unit test modulo $N$ after rational cancellation. All 396 determinant comparisons passed.
* **A deterministic short-period filter.** [Squaring the input modulus](69-prime-filter.md) and retaining positions whose gcd is prime gives a product times a sparse sum. A second measurement isolates the product. Recovering the sum from selected frequencies gives deterministic factoring for any number of distinct primes, conditional on the parity answers. [The tests](70-prime-filter-audit.md) include 16 small direct reconstructions and a separate 128-prime simulation.
* **A whole interval of coefficients.** For $n=2^tu$ with $u$ odd, $3\le h\le t$ and $r=2^{h-1}u$, the integer $(2^n-1)/(2^r-1)$ divides every $C_{n-h},\ldots,C_n$. [The proof](67-order-windows.md) gives exact gcds with $2^n-1$ in polynomial time when $r=O(\log n)$ and one index is in the interval. All 10,800 checked gcds matched.
* **A sharp correction for nearby products.** [Super Catalan numbers](68-super-catalan.md) give a certified divisor with at least $(1-o(1))k^{a+1}$ bits at every sufficiently large index $k$, for any fixed positive integer $a$, in polynomial time for that $a$. The least odd correction for all central binomials of a fixed window shape was checked with 6,722 prime-power witnesses.
* **Polynomial periods suffice.** [Two inversions over the binary field](64-small-grid-inversion.md) recover divisor classes up to sign from ordinary unshifted floor parities. [The resulting reductions](65-small-grid-factoring.md) cover all odd composites with Jacobi weights and expected polynomial extra work, or deterministically with ordinary nonunit filtering when the number of distinct primes is at most a fixed multiple of $\log b$. [The checks](66-small-grid-audit.md) recovered 38 complete integer lists by scanning the selected positions.
* **One fixed threshold for arbitrary composites.** [The spacing argument](62-jump-recovery.md) gives a constant chance of isolating a rational jump whose denominator reveals a proper divisor. Only a multiplier varies within a search. A weighted version has an efficient converse from known factors. Scanning the selected integers directly gave 47,102 correct decisions through $N=1023$, with exponential cost for the scans in general.
* **Three different levels of information.** On the [grid of denominator twice the input](63-grid-reciprocity.md) an ordinary nonunit parity is computed by Jacobi symbols. The weighted version there is equivalent on distinct semiprimes to quadratic residuosity with a supplied negative unit or randomized sampling. On a finer grid, pairs of adjacent unweighted evaluations suffice for deterministic semiprime factoring.
* **A constructive separating experiment.** [The bit lifting theorem](59-gauss-lift.md) chooses a multiplier by bisection using only the modulus and a candidate prefix. One coprime parity then separates the two possible next bits up to exact symmetries. [The rank formula](60-primitive-rank.md) determines when all such responses vanish for arbitrary odd integers. [The replay](61-parity-tests.md) includes 116 direct searches and 18,181 simulated searches per response type.

* **Direct arithmetic decisions.** [Nine identities](53-square-identities.md) cover every required prime power simultaneously. [Square offsets](56-square-offsets.md) give both decisions and the exact gcd by checking only small primes on a wider family. The finite tests include 6,676 legal inputs and 24 separately constructed examples through 65,592 bits.
* **An exhaustive classification within an explicit family.** For $d$ odd and $R$ the next power of two, [the classification](54-square-classification.md) determines when $dL^2+\sigma$ divides the specified central-binomial product for every even $L$, with one prescribed sign and integral dyadic multipliers. The [residue proof](55-residue-proof.md) combines an integer check below $2^{22}$ with a uniform character estimate. A [second classification](57-all-gaps.md) handles both signs and every dyadic multiplier for the stronger condition of coverage at each required level.
* **A formula for higher contributions.** On the reflected family $2N=2^i+2^j+2$, [the block calculation](58-lucas-blocks.md) explains when an initially absent prime reappears. Under explicit size conditions, the valuation consists of a binary submask count and a final bit. At $(29,87)$ this last bit supplies a missing prime at its fourth power. The method still needs access to the relevant primes of $2^{\gcd(i,j)}+1$.

* **A coarse interference comparison suffices.** Sum the phases $e^{2\pi i ar/N}$ over all square roots $r$ of one modulo an odd integer. The [deterministic reduction](49-loudness.md) uses a single bit comparing the magnitude to one, permitting an uncertainty interval and a bounded fraction of errors. The original frequencies are units. The logarithm of the magnitude has only nonunits at its nonconstant frequencies. Small rational arguments suffice to detect one and recover a divisor.
* **Every component survives the threshold.** [The individual frequency bound](50-individual-frequencies.md) shows that after small primes are stripped, each prime power has a designated Fourier coefficient of magnitude at least $1/(50\sqrt{s})$ in the bit itself, for $s$ distinct prime factors. [The finite tests](51-grid-experiments.md) include 13 searches with expensive tables generated from the modulus and 26 simulations with the comparison supplied by known factors through 417 bits.
* **A limitation of short sums.** [The quadratic phase bound](52-short-sums.md) excludes a short arithmetic progression of terms of the displayed Salié sum with a freely retuned magnitude threshold on every sufficiently large grid family in the theorem. It does not exclude other algorithms for the comparison.
* **One rational number per odd modulus.** [The carry identity](46-quadratic-digits.md) makes the number of ones in a binary prefix equal a known offset plus the number of modular square roots in an interval. The lower half contains an odd number of nontrivial square roots of one whenever there are at least two distinct odd prime divisors and the modulus is odd. This gives deterministic bisection and recursive factoring. The finite test passed all 114,686 unordered index pairs on $2\le N\le2047$ using explicit long quotients.
* **A change in complexity at the third power.** For denominators $(2^w-1)^2$, [Euclidean division computes the exact count](47-digit-complexity.md) in polynomial time. With exponent three, parity is $\oplus\mathrm P$-complete for arbitrary numerators even at power-of-two lengths. [Two counting theorems](48-stride-roots.md) prove completeness when either the step through square roots of one or the known square target in a consecutive prefix can vary. The ordinary consecutive prefix of roots of one used in factoring is outside both hardness proofs.
* **Exact order from two reciprocals.** [A shared even base](45-odd-digits.md) cancels the parity of odd digits at precisely the return times. It gives the order of any unit of an odd modulus from $4b+2$ nonadaptive bit queries. Four binary fractions give a separate result for the order of two. An earlier [distance comparison](44-distance-periods.md) recovered all 150 orders in two finite searches over 75 inputs.
* **One bit of a digit count.** [The digit construction](43-digit-orbits.md) treats the successive remainders of a rational number as a periodic list of distinct digits. Random quadratic functions give signs whose first four moments suffice to distinguish overlapping from disjoint stretches. Extending both stretches by the same random length makes one specified bit of the count sufficient. The proof recovers the order without knowing its scale. The count bit itself remains a computational target.
* **Ordinary scalar powers.** [The period comparisons](42-ordinary-periods.md) reduce the earlier parity requirement to one scalar exponent across four ordinary bases. A separate route uses differences of neighboring means. A finite implementation recovered 16 balanced semiprimes through 42 bits using 162 sign comparisons with exponentially long digit words.

* **One exponent bit for all multiplicities.** [The primitive component](39-primitive-powers.md) removes ambiguous directions using explicit differences of rotations. A single random odd-order base gives an injective box with high probability, uniformly over the residual integers. [The parity decoder](40-parity-readout.md) exploits a change of base to read the next bit without taking roots. Recovering one signed vector in one ring suffices. A finite implementation split 46 small products from $N$ alone, using an exponential lookup table. All eight initial misses had explicit universal periods and were recovered by narrowing the box.
* **A lower bound for learning this bit.** [The rank theorem](41-parity-rank.md) requires almost $db$ bits of log-rank for inverse-polynomial correlation in dimension $d$. It rules out even unrestricted functions of the resulting point alone and predictors using a small sum of separately computed features. A direct calculation combining both inputs can have high rank and still run quickly.

* **A public collision test on semiprimes.** The [separation argument](35-cyclotomic-separation.md) distinguishes a whole bounded family of relations using two short congruences and a count over several finite fields. In a guaranteed member of the [public family](36-collision-maps.md), ordinary equality modulo $N=pq$ occurs exactly when the difference polynomial contains the two factors $X-p$ and $Y-q$. Constructing the family and checking a proposed collision are polynomial-time operations. Finding a collision remains unresolved.
* **A translation on every integer.** [The signed divisor formula](37-divisor-shift.md) proves that multiplying by a known $N$th power moves a point by an unknown vector whose large entries locate prime residues. The calculation survives prime powers. [The measurement lemma](38-public-shift-readout.md) shows how to use weak phase correlations with training labels generated without factors. An exhaustive dictionary split 48 small semiprimes from $N$ alone. It costs exponentially many entries.

* **One fixed question has a provable cost.** Set $i=\lfloor13b/18\rfloor$ and use $j=i$ or $i+1$. On products of two primes from a specified interval, the [centered answer has exponentially small correlation](31-reciprocal-phases.md) with every real polynomial phase of fixed degree. The [bit and circuit bounds](32-bit-complexity.md) imply that a bounded-error bit-query algorithm needs linearly many input bits. Constant-depth AND, OR and NOT circuits of polynomial size fail even to obtain inverse-polynomial advantage when the two answer classes are reweighted equally.
* **The cost survives some preprocessing.** Even with [digits of a fixed number of scaled powers](33-derived-digits.md), including reciprocal and square-root words of linear length, the same model still needs linearly many digit probes. Whole-word arithmetic is outside this model.
* **An actual solver on a restricted family.** [Combining mixed congruences with divisibility](30-mixed-residues.md) uses the original $N$ as one source of agreement in an error-correcting lattice. Seven deliberately structured semiprimes from 177 to 782 bits were split from $N$ alone, each with a degree-four certificate.
* **Symmetry limits local predictions.** [The product-fiber argument](34-orbit-bound.md) gives two bounds. One counts the inputs covered by the mixed residue guarantee. The other shows why even many distinct low-cost Fourier predictions cannot supply the weak signal of note 28 on most balanced semiprimes in the stated interval.

* **Small residue counts suffice for every prime multiplicity.** [The residue method](27-residue-counts.md) uses only logarithmically many bits per count on the original integer. The same polynomial across many small fields recovers the primes without trying to match individual labels. Its degree detects every loss that matters in a sufficiently large batch.
* **Weak predictions suffice.** [The disagreement calculation](28-disagreement.md) identifies a single quadratic quantity for semiprimes. A small bias in a binary prediction, averaged over fields and masks for each input, would allow polynomial-time decoding. The general version tolerates signals that switch between prime factors. The noisy experiments supplied simulated predictions.
* **A test for simple guesses.** [The public-label bound](29-public-labels.md) controls how often a fixed pool of rational candidates can give the required signal. It suggests looking for information that varies with the field and cannot be generated from a few small rational labels.

* **All primes from one truncated polynomial.** [The low-bit reconstruction](24-divisor-moments.md) uses $O(b)$ even power sums of the divisors of the original input, with only $O(b)$ bits retained per sum. It recovers a rational function whose integer poles are the prime squares. A single marked sum over $xy=N$ supplies all these data.
* **All primes from a linear-length binary string.** [The binary construction](25-prime-traces.md) cancels composite candidates by parity and assigns each prime a distinct orbit under squaring. From $8b$ odd-index trace bits the decoder can separate all the primes, even with repeated factors.
* **One Boolean tensor network per method.** [The network analysis](26-contraction.md) gives linear-size encodings and identifies the external results used for a subexponential upper bound. The simulations tested the reconstructions with enumerated sums. They did not execute the asymptotic contraction algorithm.
* **A way to move an output cut.** [Interpolation over binary power series](23-interpolating-cuts.md) expresses a specified output block of the inverse map using only fixed-half tests on translated input intervals with changed numerators. The formula works for all odd inverses simultaneously when the block length is sufficiently divisible. There is a separate lower bound for this method when the number of blocks grows.
* **Direct second-bit calculations.** [Following the two interval boundaries together](22-moving-halves.md) gives a polynomial-time formula for every starting position at certain separations. For two classes of targets, just one unshifted half parity now determines the first missing grid correction.
* **Ordinary multiplication suffices for every prime multiplicity.** [An auxiliary prime and a polynomially bounded power of the input](21-ordinary-products.md) force an odd class of divisors even when simple factor pairs cancel. The congruence used to find them is always $xy\equiv n$. This removes the need for higher powers of an unknown variable in the earlier parity reduction.
* **Only the second bit of a count in two moving halves is needed.** For the inverse permutation $x\mapsto n/x\bmod 2B$, count how many odd inputs in one half land in the other specified half. Both halves can start anywhere. [Four second bits and elementary endpoint arithmetic](20-translated-halves.md) give an arbitrary modular rectangle parity. The first bit alone is independent of $n$. Computing the second bit efficiently remains open here.
* **The inverse-carry example has a two-scale explanation.** [An exact identity](19-carry-counts.md) gives the nonlinear correction from counts of odd carries at two adjacent lengths. The first moment itself has a closed formula with just two small modular inversions.
* **Some deep coefficients are now accessible.** Divide the odd residues modulo $2^k$ into eight equal consecutive intervals. [Two square-root calculations](16-deep-coefficients.md) give the parity of $xy\equiv n$ in any of the 64 interval pairs for every odd $n$ and $k\ge6$. The old series length there was $2^{k-3}+2$. At sixteenths an explicit correction can be necessary, as it is for $133=7\cdot19$.
* **Counting a pair just once.** With $x<y<2^h$ and $xy\equiv n\bmod 2^{h+2}$, the [unordered count](17-unordered-lifts.md) modulo two is determined by at most two bits of a modular square root or by $n\bmod16$. The general integer-product problem requires more than two extra bits.
* **One parity test would suffice for all inputs.** Counting solutions of $xy^r\equiv N\pmod{2^b}$ in two binary intervals, modulo two, can isolate a divisor even when ordinary factor pairs cancel. The exponent $r$ is a power of two at most $b$. See [the reduction including repeated primes](12-parity-reduction.md).
* **Exact cancellation and a partial algorithm.** [The mask formula](13-cancellation.md) determines in polynomial time when every output parity is zero, and the exact period otherwise. [The short-series algorithm](14-short-series.md) computes individual answers in time polynomial in the input size and the remaining series length. The latter can still be exponential.
* **The exact decision survives polynomial padding.** For every fixed $d\ge1$, a solver confined to $\max(i,j)^{d+1}\le b$ on general moduli would solve the entire problem. A product of known divisors of the larger coefficient supplies the padding. See [the construction and bit bound](11-padding.md).
* **The middle indices already suffice for balanced semiprimes.** When $p<q<2p$, both indices can stay between $\lfloor b/2\rfloor$ and $\lceil 3b/4\rceil$. At most $2L+3$ decisions are needed for a window of length $L$. Higher powers of the primes never enter these decisions. See [the prefix argument](10-middle-window.md).
* **Wider direct decisions.** For $j=b$ set $X=\min(|2^b-N-2^i|,|2N-2^b-2^i|)$. On balanced odd semiprimes, polynomial time now extends to $X\le b^K N^{1/4}$ for every fixed $K$. See [the two intervals and lattice proof](08-two-intervals-and-small-roots.md).
* **An unrestricted family and one possible exception.** For odd $N$ with $i=2d,b=3d$, every deficient prime is at most $X^3+X^2$. This gives polynomial time for polynomial $X$, with all prime multiplicities allowed. More generally a single relation bounds every candidate gcd except possibly one, which has an explicit form. See [the elimination proof](09-elimination.md).
* **At most $9b$ decisions suffice to factor a distinct odd semiprime.** The first batch finds common positions and possible anchors across different prime sizes. For equal bit lengths, the distance between the observed common word and a value computed using $\sqrt N$ restricts the leading disagreement to at most five positions. A second batch suffices. See [proof and corrected algorithm](02-linear-reduction.md).
* **Direct arithmetic shortcut.** For $j=b$ and $N=2^b-2^i\pm1$ within the indicated bit length, the answer is always yes, even with repeated factors. A short interval extends this to a polynomial-time procedure for certain nearby semiprimes. A second bound handles some unrestricted multiplicities. See [the interval theorem](03-interval-test.md).
* **A limitation of pair observations.** For $N=976724869$ every one of the 465 unordered pairs fails. Three disjoint prime signatures explain it. See [counterexamples](07-counterexamples.md).
* **Earlier selected-product problem.** An explicit search over omitted positions has a square-root acceleration. Its running time is polynomial for logarithmically many omissions. With two selected positions the bound is still exponential. See [the two-list method](04-selected-products.md).

## Reading order

1. [Binary signatures, the decoder and the common-witness oracle](01-signatures.md)
2. [The linear-query semiprime reduction](02-linear-reduction.md)
3. [The factor-free decision in special ranges](03-interval-test.md)
4. [Larger products, including prime powers and two-list evaluation](04-selected-products.md)
5. [How the chemistry, symmetry, trace and formal-series questions led here](05-origins.md)
6. [A separate coherence theorem and its safe-prime limitation](06-coherence.md)
7. [Counterexamples, including where the first linear algorithm failed](07-counterexamples.md)
8. [Two intervals, small roots and checkable polynomial certificates](08-two-intervals-and-small-roots.md)
9. [Eliminating the large powers and classifying the exception](09-elimination.md)
10. [The middle window for balanced semiprimes](10-middle-window.md)
11. [Padding with known divisors of a single coefficient](11-padding.md)
12. [Factoring through parity on binary intervals](12-parity-reduction.md)
13. [Exact cancellation and periods for products of binary subcubes](13-cancellation.md)
14. [Computing individual answers with short series](14-short-series.md)
15. [Why exact factor searches still require long series](15-precision-bound.md)
16. [Skipping a long series with three symmetries of the solution set](16-deep-coefficients.md)
17. [A closed parity formula for unordered pairs at two extra bits](17-unordered-lifts.md)
18. [A fast sum of inverse carries and two targets it cannot distinguish](18-inverse-carries.md)
19. [Closed carry sums and the difference between two ordinary counts](19-carry-counts.md)
20. [Translated half intervals and the second count bit](20-translated-halves.md)
21. [Ordinary multiplication for general factorization via a projected divisor count](21-ordinary-products.md)
22. [Moving intervals and direct calculations of the second bit](22-moving-halves.md)
23. [Reconstructing a shifted output block from fixed halves](23-interpolating-cuts.md)
24. [Prime squares as poles recovered from low bits of divisor moments](24-divisor-moments.md)
25. [Parity cancellation and a binary trace for each prime orbit](25-prime-traces.md)
26. [Two single contractions and their remaining computational cost](26-contraction.md)
27. [Recovering all primes from counts in polynomial-size residue classes](27-residue-counts.md)
28. [A second moment and recovery from imperfect binary predictions](28-disagreement.md)
29. [Counting the possible successes of public rational guesses](29-public-labels.md)
30. [Recovering a divisor from mixed modular agreements](30-mixed-residues.md)
31. [One fixed binomial question against polynomial phases](31-reciprocal-phases.md)
32. [Input bits, Fourier mass and bounded-depth circuits](32-bit-complexity.md)
33. [Digit probes after rational-power preprocessing](33-derived-digits.md)
34. [What a fixed product hides from local predictions](34-orbit-bound.md)
35. [Deterministic separation of bounded relations by cyclotomic actions](35-cyclotomic-separation.md)
36. [Local collisions and a two-variable kernel visible over the full semiprime](36-collision-maps.md)
37. [A public translation by signed divisor sums for arbitrary multiplicities](37-divisor-shift.md)
38. [Recovering displacements from correlations with publicly chosen labels](38-public-shift-readout.md)
39. [An injective box from one random odd-order base](39-primitive-powers.md)
40. [Reading a displacement with the same exponent-parity question at each stage](40-parity-readout.md)
41. [A matrix rank requirement for predicting that parity](41-parity-rank.md)
42. [Scalar periods, neighboring means and sign comparisons](42-ordinary-periods.md)
43. [A single middle bit of a quadratic count over rational digits](43-digit-orbits.md)
44. [Period search using distances to multiples](44-distance-periods.md)
45. [Exact order from two reciprocals and a binary stride identity](45-odd-digits.md)
46. [Counting square roots with a binary prefix and deterministic splitting](46-quadratic-digits.md)
47. [Polynomial time for squared denominators and parity completeness for cubes](47-digit-complexity.md)
48. [Encoding arbitrary subset weights in the step or in a known square](48-stride-roots.md)
49. [Deterministic splitting from coarse Salié comparisons at small fractions](49-loudness.md)
50. [The threshold bit contains every primary frequency](50-individual-frequencies.md)
51. [Direct sums, dyadic searches, linked grids and numerical error bounds](51-grid-experiments.md)
52. [A limitation on thresholding short progressions of terms](52-short-sums.md)
53. [Nine divisibility identities from quadratic reciprocity](53-square-identities.md)
54. [A classification of uniform divisibility on even squares](54-square-classification.md)
55. [The character estimate and the finite residue proof](55-residue-proof.md)
56. [Computing the gcd from square offsets and small primes](56-square-offsets.md)
57. [Both signs, every dyadic gap and every required level](57-all-gaps.md)
58. [Prime-power blocks and the last contribution](58-lucas-blocks.md)
59. [One parity of coprime odd integers recovers both primes](59-gauss-lift.md)
60. [The exact rank of the coprime parity and a way to remove its scale](60-primitive-rank.md)
61. [Replaying the deterministic choice of experiment](61-parity-tests.md)
62. [Recovering a divisor from one fixed bit of products](62-jump-recovery.md)
63. [Direct grid evaluations, quadratic residuosity and adjacent fine-grid measurements](63-grid-reciprocity.md)
64. [Recovering signed divisor classes from short-period floor parities](64-small-grid-inversion.md)
65. [Factoring with small rational grids](65-small-grid-factoring.md)
66. [Linear certificates, recovery checks and quarter-grid formulas](66-small-grid-audit.md)
67. [A common divisor of a growing block of consecutive coefficients](67-order-windows.md)
68. [A sharp odd denominator from super Catalan numbers](68-super-catalan.md)
69. [Squaring the modulus makes the prime contributions linear](69-prime-filter.md)
70. [Prime-gcd filter and frequency tests](70-prime-filter-audit.md)
71. [One local residue contains every primary factor](71-local-residue.md)
72. [An exact one-bit threshold from a cyclic difference matrix](72-cycle-threshold.md)
73. [Babbage's congruences and simultaneous first failures](73-babbage-window.md)
74. [Periodic classes of passing multiples and the binary obstruction](74-babbage-classes.md)
75. [Separating primes that cross a dyadic boundary together](75-babbage-recovery.md)
76. [The sparse prefix and the exact rank of remainder measurements](76-prefix-rank.md)
77. [The exact cost of one grouped zero bit in the remainder model](77-first-band-cost.md)
78. [Exact gcd from alternating sums of one rational function](78-valuation-sum.md)
79. [Sharp rational degree for a full grid of central-binomial valuations](79-endpoint-degree.md)
80. [A fixed quadratic function and the real approximation error](80-quadratic-prefix.md)
81. [One complete sum determines every prime factor](81-complete-kernel.md)
82. [Logarithmic degrees for repeated primes and quadratic interpolation](82-small-degrees.md)
83. [Recovering the negative powers from the answer itself](83-quadratic-lift.md)
84. [Four binomial and gcd sums with an exact first failure](84-binomial-windows.md)
85. [Recovery from the zeros of short binomial averages](85-window-zeros.md)
86. [Locating the largest reciprocal from rounded positive moments](86-positive-moments.md)
87. [Leading digits of divisor sums at small consecutive powers](87-log-powers.md)
88. [Fewer and shorter deterministic abundance queries](88-abundance.md)
89. [A proof by rational ratios alone](89-ratio-powers.md)
90. [A geometric equivalent at one common squared radius](90-sphere-moments.md)
91. [Reading all primary factors one low binary digit at a time](91-binary-counts.md)
92. [Counting matching endings using linear terms only](92-linear-counts.md)
93. [A single path through counts of roots of binomial polynomials](93-binomial-lifts.md)
94. [A direct decision when the difference has small odd part](94-odd-gap.md)
95. [Recovering a factor when a middle block of the difference is free](95-gap-progressions.md)
96. [Two low bits of a product carry determine a sum or difference](96-block-carries.md)
97. [Two carries suffice without factoring the smaller product](97-signed-suffixes.md)
98. [One prefix parity per binary digit](98-carry-lift.md)
99. [Two large Fourier coefficients at one fixed binary cutoff](99-carry-frequencies.md)
100. [Weak prediction on short grids suffices for deterministic recovery](100-prefix-prediction.md)
101. [A smaller batch by scoring every local candidate](101-weighted-prefix.md)
102. [How much of the input must a local predictor see?](102-local-information.md)
103. [An omitted interval in a proposed polynomial factorization sieve](103-square-sieve.md)
104. [Recovering a divisor from overlapping prime-power clues](104-residue-trees.md)
105. [A matching limit for rational interpolation on the factor hyperbola](105-local-converse.md)
106. [Where binomial functions first become dependent on a hyperbola](106-index-carries.md)
107. [Splitting a product of two shifted squares from one relation between the shifts](107-shifted-squares.md)
108. [Averaging dyadic digits at growing prime-power levels](108-prime-averages.md)
109. [One row isolates the largest prime on almost all integers](109-almost-all.md)
110. [Recovering a signature at the next power of the modulus](110-lifted-rows.md)
111. [Using agreement of orders when a powering test fails to split](111-order-agreement.md)
112. [Changing the shared order by a quadratic extension](112-quadratic-orders.md)
113. [How much of an input can survive the tests of small bases?](113-order-profiles.md)
114. [Separating with extension degrees](114-extension-degrees.md)
115. [Recovering a common direction for small power characters](115-period-classes.md)
116. [A large common order is rare for rounded polynomial exponents](116-exponent-limits.md)
117. [Changing the center while keeping every small matrix evaluation](117-matrix-ambiguity.md)
118. [TetraStereo research review and an arithmetic use of pair correlations](118-correlation-review.md)
119. [Direct decisions near rational ratios, including forced negative answers](119-rational-decisions.md)
120. [Factoring from the parity of even-length runs of consecutive integers](120-consecutive-parity.md)
121. [Recovering the largest divisor products from parity and concavity](121-divisor-hull.md)
122. [When equal reciprocal digits force a factor](122-paired-cubic.md)
123. [Recovering an unknown product carry by a second equation](123-carry-curve.md)
124. [Missing opposite ends of two valuation sums](124-capacity.md)
125. [Every odd binary section of the consecutive-sum parity is independent](125-independent-sections.md)
126. [An exact description of the cubic failures](126-gap-grid.md)
127. [Prime diffraction and an exact test for a narrow peak](127-prime-diffraction.md)
128. [Why three-prime rows collapse and how to repair some of them](128-private-columns.md)
129. [A pair of erasures measures the exact prime deficit](129-loss-and-deficit.md)
130. [Choosing a frequency by rounding a square-root expansion backwards](130-tuned-grids.md)
131. [Wider detectable peaks when the square root is near a grid point](131-wide-peaks.md)
132. [A common exponent from exact pair deficits](132-deficit-gram.md)
133. [A logarithmic number of losses suffices with exact counts](133-sparse-loss.md)
134. [A single existence bit with signed conditions](134-signed-readout.md)
135. [Repeated primes and the graph of a rational functional](135-mixed-span.md)
136. [Factoring when both primes have short rational coordinates](136-small-coordinates.md)
137. [Direct decisions with two growing carries](137-two-free-carries.md)
138. [Blind trials on disposable RSA products](138-blind-trials.md)
139. [A single description of both structured prime gaps](139-gap-cost.md)
140. [An explicit bound from differentiating the factorization](140-tangent-carries.md)
141. [Recovering just the factor sum on an arbitrary grid](141-critical-sum.md)
142. [A grid selected from the requested index](142-grid-decisions.md)
143. [What independent primes still give away](143-width-square.md)
144. [What can a selection of product digits certify?](144-product-conditioning.md)
145. [Transport of prime-pair counts at fixed product frequencies](145-prime-transport.md)
146. [Exact interval decisions and the information in a short prefix](146-odd-cells.md)
147. [A small multivariate divisibility witness is enough to split](147-quotient-cuts.md)
148. [Explicit two-coordinate bounds from cubics and quartics](148-two-coordinates.md)
149. [Carrying a forced answer across a change in the product](149-width-windows.md)
150. [A sparse set of possible cofactors is enough](150-cofactor-boxes.md)
151. [Unequal prime widths and all powers of the smaller prime](151-unequal-phases.md)
152. [Projecting away a common curve gives the one-tenth exponent](152-curve-volume.md)
153. [Using higher powers after the first curve](153-powered-curve.md)
154. [Differentiation while preserving a modular line](154-line-derivative.md)
155. [Growing the degree after finding a fixed curve](155-growing-projection.md)
156. [A small modular slope can be recovered over the rationals](156-rational-slope.md)
157. [Keeping the cofactor line gives the one-sixth exponent](157-small-line.md)
158. [Prime-index tests with growing degree](158-growing-periods.md)
159. [A finite certificate for separating two prime actions](159-finite-periods.md)
160. [How many period tests can fail together?](160-period-excess.md)
161. [One period, including several Frobenius orbits](161-single-period.md)
162. [Reconstructing a factor from linked character directions](162-linked-characters.md)
163. [Turning a short character reading into an integer factor](163-scalar-lift.md)
164. [Recovering a balanced divisor from an odd-degree equation](164-odd-degree.md)
165. [A parity argument removes the smooth quartic at the cofactor bound](165-quartic-poles.md)
166. [Reading an unknown quotient from an integer square root](166-square-readings.md)
167. [A small public modulus containing a shifted factor](167-shifted-measurements.md)
168. [What can a whole collection of square-root readings predict?](168-joint-readings.md)
169. [Decoding many possible residues without enumerating the shared exponent](169-order-decoding.md)
170. [How many predictions are needed to remove a shared exponent?](170-orientation-moments.md)

Separate discussion from the independent research assignment on [prime coordinates, stretched intervals and quantum interactions](prime-axes.md). Its physical models are not assumed in the arithmetic proofs.

## Evidence and reproducibility

The [replay guide](REPLAY.md) specifies the audits and the two compressed per-input tables. [Summary](evidence.csv) and [query counts](linear-checks.csv) distinguish direct coefficient comparisons from simulations with known factors.

| Check | Inputs | Result |
|---|---:|---|
| Linear reduction with direct coefficient comparisons | 18,181 distinct odd semiprimes through 100,000 | All factored |
| Linear reduction with a simulated oracle | 168,330 distinct odd semiprimes through one million | All factored |
| Interval decision versus explicit products | 9,584 index and modulus combinations | All matched |
| Earlier adaptive selected-product decoder | 40,408 odd composites through 100,000 | Largest prime recovered in every case |
| Two intervals and elimination | 14,801 cases including the original 9,584 | All matched explicit products |
| Small-root certificates | 16 structured examples and 3 controls | All integer certificate checks passed |
| Middle indices on balanced semiprimes | 8,407 inputs, 61,049 direct decisions | All located the correct factor interval |
| Padding via known divisors | 269,816 exact comparisons across 24,448 constructions | All preserved the decision |
| Cancellation and series calculation | 265,716 pairs of binary subcubes and powers | All full parity vectors matched |
| Factoring through the exact series | 511 odd inputs through 1,023 | All factorizations and 23,551 binomial decisions matched |
| Eighths formula for deep coefficients | 260,096 interval and target combinations | All matched using roots alone |
| Sixteenths and thirty-seconds | 4,161,536 interval and target combinations | All matched with enumerated corrections |
| Unordered closed formula at two extra bits | 16,352 targets | All matched direct pair counts |
| Translated halves | 19,349,112 prefix rectangles and targets | All parities matched |
| Projected divisor classes | 151,685 classes across 6,611 repeated components | All had odd counts as predicted |
| Divisor refinement with simulated counts | 715 odd composites below 2,048 | All produced proper factors |
| Direct enumeration of translated halves | 33 odd composites below 128 | All 786 binomial decisions matched |
| Moving-line formula | 5,590,528 signed positions | All matched boundary updates |
| Interpolated output blocks | 4,737,088 pointwise tests plus 1,236 inverse comparisons | All matched |
| Low-bit divisor moments | 269 inputs, 4,369 rational samples | All prime powers recovered |
| Composite cancellation | 32,767 odd candidates | Exactly the primes survived |
| Two independent weighted decoders | Same 255 inputs from 3 through 511 | Each matched all 9,471 decisions |
| [All-negative controls](weighted-controls.csv) | Both decoders on 30-bit and 67-bit examples | All six primes recovered from the supplied sums |
| [Small residue counts](residue-counts.csv) | 269 inputs, 14,129 field projections | All prime powers recovered |
| [Shortened residue batches](residue-controls.csv) | 16 runs across four inputs | All factors recovered |
| [Noisy predictions](noisy-decoding.csv) | Six synthetic runs across 728 fields | Six direct norm certificates, 14 exact target roots |
| [Variance checks](variance-checks.csv) | 432,784 field comparisons on 18,181 semiprimes | All second moments and reconstructions matched |
| [Mixed modular agreements](mixed-polynomials.csv) | 7 designed semiprimes, 177–782 bits | All 7 split from $N$ and passed the guaranteed bound |
| [Mixed-input decisions](mixed-audit.csv) | 657,649 index pairs | 171,389 positive, quotient and carry signatures agreed |
| [Fixed-index populations](frequency-audit.csv) | 58 rows, 2,784,573,556 pair and index combinations by histogram | 2,932 explicit coefficient checks on the small subset |
| [Derived digits](derived-digits.csv) | 34 rows, 1,358,702 pair and index combinations | Best pair improved on best single digit in 32 rows |
| [Complete product fibers](orbit-audit.csv) | 1,846,016 ordered unit pairs | All histograms and mask second moments matched |
| [Local cyclotomic tests](cyclotomic-local.csv) | 10 supplied dependencies | All certified and split at the first comparison |
| [Global collisions](cyclotomic-global.csv) | 36 planted comparisons on 6 semiprimes | Corrected bounds and all coefficient hashes independently checked |
| [Compression bounds](cyclotomic-sizes.csv) | 14 parameter sets up to 782 bits | Integer size certificates only |
| [Signed shifts](orbit-shifts.csv) | 1,753 comparisons on 264 inputs | All identities held, including 124 fields with coincident prime residues |
| [Public-label dictionary](public-labels.csv) | 48 small semiprimes, 494,592 labels on successful branches | All split, 212,700 shifted matches |
| [Primitive box bounds](primitive-bounds.csv) | 14 known-factor inputs of 177–782 bits | Upper bounds below 3.36% for loss of injectivity, simulated parity streams checked separately |
| [One-bit decoder](parity-readout.csv) | 46 small semiprimes, 1,346 actual parity lookups on successful paths | 38 split at original width and 8 at half width, with all 8 periodic obstructions verified |
| [Necessary rank](parity-rank.csv) | 14 parameter sets at correlation 1/2 | 13 positive log-rank bounds, one trivial after rounding |
| [Weighted binary digit comparisons](power-slopes.csv) | 16 balanced semiprimes, 12–42 bits | All split, 162 signs independently checked |
| [Digit overlap tests](digit-orbits.csv) | 21 rows on seven moduli, 802,816 mask and extension combinations | All rate comparisons and digests reproduced, with direct digit enumeration |
| [Distance searches](distance-periods.csv) | 75 inputs in two modes | 150 orders, 65 proper first-base splits in each mode |
| [Paired reciprocals](paired-digits.csv) | 3,326 units, 95,388 parity answers | All orders recovered by direct long division |
| [Binary order of two](binary-powers.csv) | 255 odd inputs, 34,808 prefix answers | Both strides and the combined orders matched |
| [Exact root counts](quadratic-counts.csv) | 83,200 progressions covering 6,435,743 positions | All exact counts matched direct squaring |
| [Binary decision test](binary-decisions.csv) | 2,046 moduli, 114,686 unordered index pairs | 32,317 positive, with all 11,374 prefix answers independently verified |
| [Squared denominators](square-digits.csv) | 67,689 direct comparisons, 14 additional long lengths | Euclidean calculation matched all corrected checks |
| [Subsets in intervals](subset-digits.csv) | 508 targets over ten lists | 5,570 subset masks matched the roots, descriptions checked only for large prefixes |
| [Subsets by varying the step](stride-roots.csv) | 2,504,320 positions over 508 targets | 284 odd counts, positions and short descriptions independently checked |
| [Subsets by changing the square](target-roots.csv) | 2,504,320 positions at step one | 626,080 inside the prefixes, the same 284 odd counts |
| [Direct Salié sums](salie-direct.csv) | 22,076 unit inputs on 133 odd moduli | All bits agreed with root magnitudes, using 19,195,616 summands |
| [Root spectrum](root-spectrum.csv) | 13 moduli, 7,962,624 table queries | All primary blocks recovered, two searches missed some designated frequencies |
| [Linked frequency grids](root-grids.csv) | 26 runs, 20–417 bits | All recovered the given primary blocks from simulated responses, including 13 runs with erasures |
| [Margin audit](root-grid-margins.csv) | 23,070,837 shared grid positions | All comparisons passed the stated binary64 Taylor error check |
| [Short sums](salie-windows.csv) | 247,839 positions in 27 rows | Three truncated lengths and all optimized cutoffs independently replayed |
| [Square identities](square-checks.csv) | 288 exact products | 572 required prime powers covered |
| [Square classification](square-classification.csv) | 2,097,151 odd parameters | Seven special pairs beyond the complementary cases |
| [Half multipliers](square-halves.csv) | 4,095 character tests | Explicit mismatches for every parameter checked |
| [Both signs and all tested gaps](square-gaps.csv) | 3,062 parameter choices | 18,983 divisor checks and 3,024 explicit prime misses |
| [Square offsets](square-offsets.csv) | 6,676 valid inputs | 5,754 positive and 922 negative decisions matched |
| [Combined divisors](square-large.csv) | 24 constructed examples | Exact gcds recovered with prescribed small-prime deficits |
| [Higher blocks](lucas-blocks.csv) | 2,778,960 prime-power levels | All corrected predictions matched |
| [Dyadic recovery](lucas-dyadic.csv) | 280 instances through 540 bits | 250 positive and 30 negative answers |
| [Parity lift](gauss-direct.csv) | 116 direct searches | 673 responses from 3,610,043 positions |
| [Parity census](gauss-census.csv) | 18,181 simulated searches | 269,129 factor-supplied responses |
| [Flip lift](flip-direct.csv) | 116 direct searches | 813 second bits from 8,463,680 positions |
| [Flip census](flip-census.csv) | 18,181 simulated searches | 338,906 factor-supplied responses |
| [Rotation ranks](gauss-rank.csv) | 3,577 profiles | 254 zero and 151 constant-one profiles |
| [Prime extensions](gauss-prime.csv) | 390 cases | Three direct responses compared in each case |
| [Denominator search](jump-recovery.csv) | 340 odd composite splits | 23,376 literal parity evaluations and 47,102 coefficient tests |
| [Coarse grid](jump-grid.csv) | 53,186 unweighted and 286,052 weighted evaluations | All compared with Jacobi expressions |
| [Reciprocal jumps](jump-prefix.csv) | 18,181 semiprimes | 144,894 simulated adjacent pairs and 6,934 early gcd splits |
| [Short-period kernels](small-grid-kernels.csv) | 54 odd primes through 257 | All 17,448 folds and 108 base ranks matched |
| [Short-period recovery](small-grid-recovery.csv) | 459 prime tables on 13 inputs | 38 complete lists from 16,858 literal queries |
| [Quarter grid](quarter-grid.csv) | 6,820 flip comparisons | 6,952 additional special evaluations |
| [Consecutive divisibility](order-windows.csv) | 40 parameter pairs | 783 predicted bits, 13 deficits one position farther left |
| [Mersenne gcds](order-decisions.csv) | 10,800 ordered trials | 10,774 positive and 26 negative decisions |
| [Super Catalan products](super-catalan.csv) | 48,304 exact tests | 6,722 further witnesses for the correction |
| [Large window constructions](super-catalan-large.csv) | 11 pairs up to 1,574,602 bits | Designed cases, exact coefficient checks only through index 16 |
| [Prime-gcd parity](prime-filter.csv) | 63 auxiliary pairs on 16 inputs | 3,676 literal answers, 18 unusable pairs and all 16 lists recovered |
| [Frequency decoding](prime-spectrum.csv) | 1,881 cases on 22 inputs | 1,661 accepted and all labels recovered, 220 predicted losses |
| [Many-prime simulation](prime-many.csv) | 9 inputs through 999 bits | Known factors used for design and coefficient vectors |
| [Rational cycle entries](cycle-residue.csv) | 34 exact entries | All matched the Laurent residue and recovered all blocks |
| [Integer moments](cycle-moments.csv) | 8,190 inputs | All blocks recovered using known-factor CRT residues |
| [Cycle threshold](cycle-threshold.csv) | 396 determinants on 28 inputs | 636 local comparisons, 144 positive and 252 negative decisions |
| [First failure](babbage-window.csv) | 133,191 parameter pairs | 1,220,276 interval congruences and 6,114 prime powers checked |
| [Local classes](babbage-classes.csv) | 191 indices | 86 admitted a multiple, including 36 of 41 in the classified family |
| [Binary periods](babbage-periods.csv) | 254 indices | 2,396,744 binary classes and eight full periods checked |
| [Shifted dyadic tests](dyadic-bands.csv) | 554,262 decisions on 21 inputs | 101 projections had collisions, all 88 first-interval primes recovered |
| [Fixed batches](babbage-moments.csv) | 3,119 samples on 22 inputs | 249 integer moments and all full factorizations matched |
| [Sparse prefix](sparse-prefix.csv) | 395,004 positions | 5,068 central gcds and 155,496 grouped entries matched |
| [Remainder rank](remainder-rank.csv) | 726 systems and 7,965 single probes | All 14 sharp witnesses worked, no recovery below the bound |
| [Grouped zero test](prefix-all.csv) | 340 odd composites through 1023 | 361 component checks and 340 invisible differences |
| [Nonzero certificates](prefix-certificates.csv) | 382 subsets | 21 strictly cheaper certificates and 382 alternative rows checked |
| [Normalized valuations](valuation-scan.csv) | 4,094 inputs | 274,430 exact gcds and 77,401 positive decisions |
| [Deeper prime powers](valuation-depth.csv) | 20 inputs | 533 local comparisons and 57 exact rational sums |
| [Endpoint degree](endpoint-degree.csv) | 19 grids | 655 values and 730 residue classes, with 485 denominators singular before cancellation |
| [Quadratic prefixes](quadratic-prefix.csv) | 22,528 rows | 39,896 odd-multiplicity bits, 330 first even crossings and 4,094 recursive recoveries |
| [Real approximation](quadratic-approximation.csv) | 36 cases through 2,048 bits | 15 direct errors and 21 certified bounds, with two different modular errors in every case |
| [Complete sum](complete-kernel.csv) | 1,022 inputs | 7,474 exact moments and 6,628 second-stage moments |
| [Lower-degree sums](small-degrees.csv) | 2,046 inputs | 7,992 local valuations and 354 squarefree recoveries |
| [High multiplicities](degree-depth.csv) | 20 local computations through exponent 180 | 469,024 term evaluations with a given prime and nine direct checks |
| [Quadratic interpolation on rough inputs](quadratic-rough.csv) | 4 products with three or four primes | 52 samples and 24 exact moments |
| [Successive corrections](quadratic-lift.csv) | 503 inputs through five distinct primes | 674 samples, 1,159 exact moments and 503 factor lists |
| [Four window sums](window-envelope.csv) | 42,363 widths | 11,518,589 individual divisibilities and 9,198 arbitrary shift lists |
| [Zeros of binomial averages](window-zeros.csv) | 10 direct scans and 4 supplied-factor simulations | 4,184 direct bits and 12,243,648 simulated bits |
| [Rounded moments](hankel-small.csv) | 511 odd inputs | 1,533 recoveries for each of two separately tested functions |
| [Crowded spectra](hankel-large.csv) | 6 larger inputs with supplied observations | 12 recoveries per function through 65 bits |
| [Bilinear congruences](bilinear-counts.csv) | 50 odd inputs through 101 | 698 convolutions, 448 in the decoding range |
| [Original binomial audit](hankel-original.csv) | 4,094 inputs | 274,430 exact gcd comparisons and 34 independent raw divisor sums |
| [Logarithmic extraction](log-powers.csv) | 517 inputs | 1,545 recoveries and 4,020 independent logarithm comparisons |
| [Abundance decisions](abundance-bit.csv) | 6 supplied-factor simulations | 118,470 exact bits and 6 full recoveries |
| [Rational extraction](ratio-powers.csv) | 517 inputs | 1,545 recoveries and 35,988 exact ratio checks |
| [Lattice spheres](sphere-moments.csv) | 8 direct smaller shells and 11 simulated full-scale cases | Two smaller shells outside the sufficient precision bound, 19 factor lists recovered |
| [Binary recovery](binary-counts.csv) | 16,383 odd moduli in each mode | 237,509 quadratic and 5,956,020 linear threshold bits supplied by known blocks |
| [Direct ring counts](binary-direct.csv) and [original gcds](binary-gcds.csv) | 511 odd inputs | 63,146 extra count checks and 42,494 original gcd comparisons |
| [Binomial lifts](lift-path.csv) and [lattice certificates](lift-certificates.csv) | 18,181 semiprimes and 12 larger certificates | 46,211 short-path tests, 76 complete root scans |
| [Small gap census](gap-small.csv) | 18,181 semiprimes | 1,019 splits including all 854 guaranteed cases |
| [Unit](gap-large.csv) and [dense](gap-dense.csv) shared residues | 18 constructed cases through 2,047 bits | All split from the product alone |
| [Middle-gap search](gap-middle.csv) and [square roots](gap-roots.csv) | 18 constructed cases and 131,070 targets | 18 integer certificates and exact agreement on all residue sets |
| [Two-bit carries](carry-pairs.csv) and [one-bit lifting](carry-lift.csv) | 18,181 inputs per method | Correct short residues and full splits with supplied answers |
| [Direct prefix counts](carry-direct.csv) | 798 small inputs | 84,736 parity identities and 798 factors by division |
| [Recursive](suffix-census.csv) and [direct](suffix-direct.csv) suffix search | 50,752 inputs | 1,744 and 7,459 splits. 43,293 direct misses |
| [Complete trial sets](suffix-exact.csv) | 8,802 cutoffs | All sets agreed, including the 12,176 successful trials |
| [Constructed chains](suffix-chains.csv), [prime proofs](suffix-primes.csv) and [large direct runs](suffix-large.csv) | 5 chains, 15 lifts | All split. 320 primes certified recursively above 2 |
| [Original coefficient decisions](suffix-decisions.csv) | 7,474 successful input records | 3,868,208 comparisons with independent carries |
| [Full](carry-spectrum.csv) and [odd](carry-spectrum-odd.csv) spectra | 24,420 nonexceptional slope ratios | Both magnitudes above $1/32$ in each numerical transform |
| [Order-filtered grids](prefix-order.csv) | 340 odd composites | Correct local residues on 2,514 corrupted grids |
| [Weighted interpolation](prefix-weighted.csv) | 12 simulations on 4 inputs | All 12 roots correct, 8 sufficient norm inequalities |
| [Local ambiguity](prefix-local.csv) | 1,501,316 product-pattern pairs | Exhaustive maxima and symmetry checks through prime 31 |
| [Square-sieve audit](sieve-stages.csv) | 137 stages over 7 input and branch pairs | Corrected counts matched. Applying the positive-quotient bound to the full interval failed at 38 stages |
| [Prime-power trees](tree-orders.csv) | 363 trees | 4,719 valuation minima checked |
| [Initial](tree-polynomials.csv), [centered](tree-centered.csv) and [subdivided](tree-intervals.csv) polynomials | 11 rows on 5 constructed products | 8 strict norm bounds, verified divisors for all 5 products |
| [Local ranks](index-ranks.csv) and [public congruences](index-public.csv) | 7,708 local and 63 global rank checks | All agreed, including repeated prime factors |
| [Scaled index](index-flow.csv) and [optimality certificates](index-occupancies.csv) | 1,640 comparisons and 5 large degrees | All small results matched full minimization. All 5 large results certified through degree $2^{1024}-1$ |
| [Public determinant ratios](index-carries.csv) | 62 inputs | 4,688 determinant valuations and 1,724 decisions matched |
| [Shifted squares](shift-squares.csv) and [prime proofs](shift-primes.csv) | 26 inputs, 52 reference primes | All split in 1,067 candidate tests with the indicated choice |
| [Row census](row-census.csv) and [failures](row-failures.csv) | 161,102 odd squarefree composites | Full-row decoder split 161,092 with simulated bits |
| [Recursive row sample](row-sample.csv) | 4,096 input draws | 1,727 squarefree composite residuals all split using simulated off-diagonal answers |
| [Lifted census](lifted-census.csv) and [modular comparisons](lifted-products.csv) | 208,293 odd integers having multiple distinct primes | Every input had a qualifying lifted row. All 175 streamed product comparisons passed on the ten earlier failures |
| [Supplied exponents](order-lattice.csv) and [input-derived shifts](order-shifts.csv) | 23 polynomials on 11 products | 21 strict norm inequalities, 22 verified root hits |
| [Quadratic group tests](order-quadratic.csv) | 12 products, 120 generators across inputs | 100 immediate splits and 20 on lowering the exponent |
| [Order profiles](profile-blocks.csv) | 1,253,428 input and cutoff pairs | All gcd partitions agreed with the lists computed locally from reference factors |
| [Extension degrees](period-powers.csv) | 13 selected products | 13 period splits and 23,881 matching decisions |
| [Small characters](period-classes.csv) | 330 single or paired tests | 94 proper splits, 32 with both constituent characters nonzero at the target |
| [Perturbed rows](matrix-perturbations.csv) | 12 pairs of rows, 94 derivative identities | All centers flipped the decision, 11 examples include matrix tests |
| [Pair correlations](pair-bands.csv) | 49,999 odd inputs, 1,409,419 measurements | All reference factorizations recovered, including 17 reversal cases |
| [Rational models](rational-models.csv) and [constructed misses](rational-misses.csv) | 706,654 ideal product classes and 27 semiprimes | All classifications matched, all selected prime pairs missed exactly one prime |
| [Wide](rational-bands.csv) and [narrow](rational-tight.csv) size intervals | 4,024 cases and an overlapping subset of 1,697 | 286 decisions and 353 decisions respectively, no false certifications |
| [Consecutive runs](consecutive-runs.csv) | 100,000 odd integers | 326,339 runs, all counts equal the geometric divisor count |
| [Prefix controls](consecutive-prefix.csv) and [projected intervals](divisor-arcs.csv) | 6,302 movable cutoffs and 194,255 arcs tested | All prefixes correct, every projected path covered a required arc |
| [First interval](consecutive-first.csv) and [largest products](divisor-hull.csv) | 3,242 cutoffs and 183,624 parity windows | 57 endpoint corrections, 16 successful prime recoveries with up to 12 factors |
| [Paired cubic](paired-cubic.csv) | 27,291 cases and 1,022,075 cubics | 5,704 splits, including every agreement |
| [Prime examples](paired-primes.csv) and [outside controls](paired-outside.csv) | 25 selected prime pairs and 11 outside the size bounds | 16 splits, 9 certified disagreements, 11 counterexamples to removing the bounds |
| [Product carry](carry-lattice.csv) and [prime certificates](carry-primes.csv) | 8 constructed integer products and 2 certified prime pairs | All factors recovered with one short lattice certificate per product |
| [Opposite ends](capacity-gaps.csv) | 5,130 base and index choices | 2,783 forced negatives, 93 positives outside the factor-count promise |
| [Failure geometry](gap-grid.csv) and [new sample](gap-grid-holdout.csv) | 27,291 prior and 5,280 fresh cases | All classifications exact, 976 more fresh splits on a finer grid |
| [Third harmonic](scaled-thirds.csv) and [odd harmonics](scaled-controls.csv) | 9 constructed and 4,839 fresh misses | 9 selected recoveries, 81 fresh recoveries with odd multipliers through 15 |
| [Matched triples](triple-failures.csv) and [15-bit triples](triple-holdout.csv) | 235 and 501 nonisolating triples at 14 and 15 bits | 182 and 399 original full-word misses, every one repaired in four edits or fewer |
| [Deficits](link-deficits.csv) and [local states](link-qubits.csv) | 503,804 arithmetic decisions and 1,724 state simulations | Exact agreement with independent carry counts, including 250,324 unit deficits in the full census |
| [Tuned products](tuned-pairs.csv) and [prime pairs](tuned-primes.csv) | 16 constructed and 5 prime-pair products | All 21 short certificates passed the finite checks, 20 meet the simplified bound |
| [Gram recovery](gram-recovery.csv) and [local controls](loss-controls.csv) | 924 products, 1,962 direct Gram entries and 27,993 signed patterns | All exponents and splits verified, all direct comparisons agreed |
| [Threshold words](loss-prefix.csv) and [signed decoding](signed-readout.csv) | 26,226 multiset recoveries and 27,139 factorizations | All matched known labels with simulated oracle access |
| [Mixed spans](mixed-span.csv) and [lattice recovery](mixed-graph.csv) | 9,635 input and length pairs and nine lattice runs | Every tested space retained all valuation vectors, all nine exponents gave a split |
| [Public products](blind-public.csv), [splits](blind-splits.csv), [controls](blind-scales.csv) and [additional search](blind-extra.csv) | 23 fresh products with prior commitments | 12 verified splits including two small random products |
| [Decisions](blind-decisions.csv), [independent score](blind-score.csv) and [unfiltered follow-up](blind-unfiltered.csv) | 357 test cells and 66 follow-up lattice runs | All 39 declared bits correct, 318 abstentions, no new splits |
| [Gap measurements](gap-cost-public.csv) and [blind scores](gap-cost-score.csv) | 12 recomputable pairs and 11 still hidden | All ten structured and no ordinary pairs met the half-width test |
| [Jacobian checks](carry-jacobian.csv), [six](carry-six.csv) and [five row spans](carry-slices.csv), [threshold cases](carry-threshold.csv) | 112 stress and 5 threshold inputs | 97 stress and all 5 threshold cases split |
| [Index-selected grids](grid-open.csv), [retries](grid-retry.csv) and [displaced centers](grid-displaced.csv) | 68 and 26 constructed cases | 46 and 18 splits respectively, all by verified discriminants |
| [Singular systems](grid-singular.csv) and [critical values](grid-critical.csv) | Six products, two eliminations on each | Six degree-five conditions and six cubics gave the correct factors |
| [Initial public decisions](width-public.csv), [exact public decisions](odd-public.csv) and [independent census](width-census.csv) | Eleven hidden products and 13,358 separate known pairs | Same counts on the eleven, zero errors in 1,214,463 definite census answers |
| [Initial bit comparison](width-bits.csv), [refined comparison](odd-bits.csv) and [prefixes](odd-prefix.csv) | 153,159 equal-width products | At width 13 all 1,404 gains by a two-bit certificate were covered by the refined test |
| [Boundary and interior tests](odd-endpoints.csv) | 203 index configurations | 48,983 agreements with explicit interval unions |
| [Cubic rows](blocks-cubics.csv), [shared conics](blocks-curves.csv) and [quartic rows](blocks-quartics.csv) | 20, 12 and 14 constructed systems | 18, 12 and 14 verified splits respectively. Both misses were outside the cubic hypothesis |
| [Three windows](width-windows.csv) | 45,632 products, 22,629 outside the windows | 25,037 additional yes and 26,472 additional no answers with no errors |
| [Cofactor census](cofactor-screen.csv) and [tile geometry](cofactor-tiles.csv) | 436,152 mixed queries and a separate 16,039 candidate occurrences | 9,023 tiny lists checked by divisibility and all four geometric ranks exercised |
| [Dense comparison](cofactor-dense.csv) | 6,969 products | 15 opposite-answer pairs two units apart, including six differing in exactly one bit |
| [All powers](phase-branches.csv) and [control cutoff](phase-control.csv) | 17,118 accepted intervals shared between the tests | Both retained all 4,307 intervals with a non-jump integer witness |
| [Cubic intersections](projected-boxes.csv) and [quintic intersections](quintic-boxes.csv) | 22 and 10 constructed systems | All 32 yielded verified divisors, up to 2,048 bits |
| [Projected curves](projected-curves.csv) and [double powers](double-curve.csv) | Eight and nine deliberately supplied curves | Every projected lift gave a verified split. The experiments share some generated inputs |
| [Dense band](threshold-blocks.csv) | 28 structured products and 14 controls | 28 and zero verified splits respectively |
| [First increase](projected-screen.csv) and [second increase](powered-screen.csv) | 13,357 prime pairs | 5,549 and 5,725 added small-list decisions checked against prime-base carries |
| [Exponent arithmetic](curve-budgets.csv) and [polynomial convolution](curve-powers.csv) | Twelve branches and 19,200 polynomial pairs | Every arithmetic margin was positive and every membership test agreed |
| [Matrix derivatives](line-directions.csv) and [symmetries](line-symmetry.csv) | Twelve sextics and fifteen algebraic controls | Twelve verified splits and fifteen coprime constant derivatives |
| [Degree seven](line-seventh.csv) and [integer planes](kernel-cubics.csv) | Eight constructed systems and twelve smooth cubics | Eight verified splits. All plane checks passed, with zero splits by that derivative shortcut |
| [Slope equation](slope-identity.csv) | 25,380 synthetic tuples | 71 exact zeros with denominator and height checks |
| [Limits](line-budgets.csv), [affine](line-padding.csv), [slope](slope-padding.csv) and [plane](kernel-padding.csv) estimates | 20 leading-term and 92 polynomial comparisons | All exact tests passed, including the cases with zero leading margin |
| [Growing degree](line-screen.csv) and [small integer form](kernel-screen.csv) | Same 13,357 prime pairs | 5,344 and 9,271 added mixed decisions independently checked by carries |
| [Volume controls](line-volume.csv) | 195 exact Gram determinants | All passed the volume bound. Eleven refute the stronger estimate with no loss |
| [Degree ten](kernel-tenth.csv) | Ten constructed systems of 127 to 384 bits | Ten verified divisors. One pair of rows satisfied both sufficient norm bounds without subdivision |
| [Complete pairs](period-pairs.csv) and [targeted high indices](period-high.csv) | 2,266 scans and 18 targeted tests | 124 proper splits in the scans. Nine targeted hits and nine control misses |
| [Near](period-near.csv) and [displaced](period-dense.csv) comparisons | Twelve products in each group | All 24 split at index 11 after the specified smaller lists missed |
| [Generator labels](period-labels.csv) and [certified comparisons](period-certified.csv) | 2,560,000 pairwise evaluations and 20 products | Exact diagonal zero pattern and 20 verified splits |
| [Matched controls](period-controls.csv) and [primality checks](period-primes.csv) | 20 repeated positive cases and 60 additional controls | All first gcds verified independently. No control produced a proper divisor |
| [Order excesses](period-excess.csv) and [forced failures](period-faults.csv) | 1,540 excesses and 11 false passes | All aggregate divisibilities verified. A shift of at most three repaired each planted failure |
| [Single period](period-single.csv) and [several orbits](period-orbits.csv) | 40 one-orbit powers and eight multiple-orbit powers | All 48 splits and carry decisions reproduced, including 20 with enlarged exponents |
| [Linked inputs](scalar-inputs.csv) and [readings](scalar-readings.csv) | Twelve constructed progressions and 526 power tests | No proper reading gcd. All readings verified by a second calculation with 83 minimal polynomials. The simpler base-2 control at a different exponent already splits all twelve |
| [Recovered roots](scalar-roots.csv) and [coefficient decisions](scalar-decisions.csv) | Six direct hits and six integer-polynomial certificates | All twelve factors verified. All 162,540 ordered decisions matched |
| [Projected cubics](odd-cubics.csv) | Nine constructed divisor equations | Seven verified recoveries through 256 bits and two misses. All nine lattice membership checks passed |
| [Projected margins](quartic-margins.csv) and [quartic poles](quartic-poles.csv) | 35 exact exponent calculations and ten smooth quartics with marked lines | Two critical rows. All ten marked fibers had one unramified point |
| [Square-root probes](square-probes.csv) and [integer census](square-scan.csv) | 16 progressions through 277 bits and 523,773 integer pairs | 16 direct cubic recoveries, also split by base two. All 137,337 eligible integer pairs recovered |
| [Shifted divisors](shifted-measurements.csv) and [balanced census](shifted-census.csv) | 12 constructed products with composite divisors and 45,731 ordinary prime pairs | 12 independently checked lattice certificates. 519 pairs met the exact condition in the bounded scan |
| [Joint cells](joint-cells.csv) | 49 strip and modulus pairs | Two enumerations agreed on all counts and best local guesses |
| [Order probes](order-probes.csv), [roots](order-roots.csv) and [controls](order-controls.csv) | 196 character powers and six joint polynomials on constructed progressions | Six certified recoveries. No hits in 66 individual and six pruned controls. Base two at the ordinary exponent split all six |
| [Order moments](order-moments.csv) and [covering bounds](order-covers.csv) | 64 moment tests and 16 conditional searches | Exact counts, recurrence and 512 lower bounds agreed. At target 130 the unrestricted 92,160-state test required at least 955 profiles and admitted a construction with 5,760 |

The larger census contains the smaller one. These checks do not establish a complexity bound. The logical and arithmetic bounds are given separately in each note. The mathematical statements are research derivations, without formal verification or a claim to historical priority.

## Remaining task

The [unshifted count](205-period-digits.md) or a fast way to read the [Gaussian central coefficient support](206-gaussian-digits.md) would suffice for a classical algorithm of expected polynomial time with verified answers. The complete sum with shifted targets has a deterministic reduction and also gives discrete logarithms in known cyclic subgroups. These are distinct sufficient conditions.

For the [directional averages](194-direction-contrast.md), one sufficient unresolved input is the parity of [a complete Jacobi sum](202-period-parity.md) on the clean period polynomials, using the prime supply in note 192. Another is [a short list of exact counts of consecutive units](201-avoidance-slope.md), which suffices unconditionally. The number of requested counts is polynomial. Their present implementations scan exponentially many possible starting positions.

The [profile bound](170-orientation-moments.md) identifies what remains after reducing the input to a family of character directions. The unresolved problem is to use a global arithmetic condition, such as exact divisibility by the lifted factor, to narrow the viable exponents without searching through all possible states. On arbitrary composites the [order criterion](169-order-decoding.md) also needs a sufficient source of residue sets.

The [linked reconstruction](162-linked-characters.md) removes the need for different character behavior at the two primes given a suitable exponent, at a cost of $b^{O(\log\log b)}$. A universal supplier of that exponent and a polynomial-time way to finish the reconstruction remain missing. The [bound across orders](160-period-excess.md) gives a different sufficient criterion when several separating orders are available.

In [the dense example](150-cofactor-boxes.md), $3/8<N/2^{2w}<2/5$ and the query $(w+1,w+1)$ asks precisely whether $3q<2^{w+1}$ for the larger prime $q$. At least $2^w/32$ possible cofactors survive. Products 24,881 and 24,883 illustrate opposite answers with only one differing bit.

[The cofactor proof](150-cofactor-boxes.md) can leave a dense three-dimensional lattice or an oversized two-coordinate box. Its line is small enough for [the plane argument](157-small-line.md), but the product of the radii can still exceed $b^K N^{1/6}$. The [arbitrary-width procedure](151-unequal-phases.md) leaves opposite answers possible on some continuous intervals. A general way to produce a sufficiently small representation for [the splitting theorem](147-quotient-cuts.md) remains missing. Repeated prime factors also need the full valuation counts.

The [exact continuous classification](146-odd-cells.md) allows real splits of the same product. Integer divisibility singles out the actual pair. For mixed cases the matching witnesses in the digit theorem generally have different products, agreeing only at the specified positions. A universal procedure can read the full input and must also handle unequal widths and prime multiplicities.

The [critical sum method](141-critical-sum.md) still needs a short residual for the true half-gap. The [phase argument](142-grid-decisions.md) forces it under additional inequalities. A general method would have to handle other phases and large gaps, and address the full set of two-index instances and multiplicities.

The [gap statistic](139-gap-cost.md) needs the hidden factors for its direct evaluation. A short description by itself can still leave exponentially many choices. [The tangent test](140-tangent-carries.md) makes the size condition explicit on one family but needs a small-coordinate description or different equations to apply across the rest.

[The coordinate theorem](136-small-coordinates.md) still needs a way to generate sufficiently small representations from arbitrary inputs. A radix decomposition increases the dimension as it lowers the digit size. The theorem's height bound is dimension dependent. The successful short relation on structured inputs has no proof of success for ordinary random products, and all 66 additional trials on the eleven unresolved ones missed.

The [signed existence test](134-signed-readout.md) needs a prime satisfying all positive and negative conditions at once. A standard pair of losses cannot directly require a one. The [prefix method](133-sparse-loss.md) needs exact counts and sometimes more than two losses. The [Gram method](132-deficit-gram.md) keeps the original pair but still needs integer deficits on powers, and [its mixed extension](135-mixed-span.md) lacks a universal span guarantee. These are distinct changes to the original observation model.

The [loss construction](129-loss-and-deficit.md) supplies a circuit, not a fast classical way to compute its contrast. A useful symbolic readout would need to resolve a unit deficit. The [grid construction](130-tuned-grids.md) detects only a narrow peak. Covering all gaps requires a different choice of spacings or a way to extract information from the intervening phases. The counting bound in section 5 explains why varying the small multiplier alone is insufficient for this guarantee.

The [curve argument](123-carry-curve.md) leaves one carry free but still has to list the combined carry. It also needs near alignment of the sum of the reciprocal arguments and a reason that both bits must be one. A second arbitrary index on a squarefree modulus can cover a missing prime. The [power obstruction](124-capacity.md) does not decide general inputs with an unknown number of prime factors.

The fixed parity in [note 120](120-consecutive-parity.md) calls for a generator that does not enumerate a range of size comparable to the square root of its argument. The deterministic reductions of [note 121](121-divisor-hull.md) require that same generator and additional control of interference between products of widely separated sizes. The residue criterion of [note 119](119-rational-decisions.md) gives no answer in a mixed interval unless further constraints eliminate the conflicting choices.

The pair reconstruction still needs the weighted sums. The ambiguity under matrix evaluations leaves the exact binomial power available for a stronger argument. The result on exponents applies to specified formulas and target orders. It does not rule out general polynomial-time programs. On the progression family [shared scalar enumeration](162-linked-characters.md) now handles the exceptions in slightly superpolynomial guaranteed time. The polynomial-time guarantee of [note 163](163-scalar-lift.md) still requires a size condition.

The density-one reduction needs the actual divisibility answers. Its exceptions cannot be dismissed in a universal algorithm. Nor does multiplying an exceptional input by a random integer justify treating its retained prime factors as random. The order-based approaches need a polynomial-time source of exponents that work at a prime on each input. Trying a few offsets or extension parameters has no such guarantee.

For [the rank test](106-index-carries.md) the prime-dependent floor sums must be bypassed or evaluated collectively without first finding a prime. The scaled optimization removes the degree-sized search for each specified prime. It leaves the global unit test unresolved. For [the shifted-square method](107-shifted-squares.md) the open problem is to generate short covering lists or remove the shift condition. The [interpolation limit](105-local-converse.md) concerns only locally integral functions with substantial real coverage.

At the frontier of [note 101](101-weighted-prefix.md), a generator can use all of $N$ to produce signed vectors indexed by the public primes and grid coordinates. Its absolute correlation must average at least $1/B$ for each input. The [local model](102-local-information.md) excludes using only $N\bmod\ell$ with a short shared message on the specified batches. It does not exclude global arithmetic. For [the direct search](97-signed-suffixes.md), expanding the two centered trial ranges by polynomial factors cannot suffice. Finding a polynomial list of displaced trials computed from $N$ remains a distinct possibility.

The direct methods in [notes 94](94-odd-gap.md) and [95](95-gap-progressions.md) need either an appropriate gap or a suitable input-dependent list of progressions. A short catalogue reused across inputs cannot cover every balanced pair under the proved criterion. For unrestricted inputs the [binary decoder](91-binary-counts.md) still needs efficient evaluation of its count bits. Its direct implementation begins by scanning for idempotents. On semiprimes even the [binomial lift count](93-binomial-lifts.md) is already a linear expression in the unknown sum of the two primes.

The missing step for [the rational proof](89-ratio-powers.md) is to obtain its rounded ratios without first finding the factors. The stronger data of [note 87](87-log-powers.md) suffice, as do the single abundance bits of [note 88](88-abundance.md) on the specified inputs. Every queried integer has a known coprime multiplier and an unknown part that is a power of the same residual modulus. The multipliers are large but have polynomially many bits. Efficient decoding and smaller queries do not yet give efficient generation. A separate target is evaluating the constant-radius geometric data of [note 90](90-sphere-moments.md) to its stated precision, including the arithmetic correction beyond the leading volume term.

For squarefree inputs with small prime factors removed, [note 83](83-quadratic-lift.md) needs just $\sum_{t=1}^m(-1)^{t-1}\binom mt Q(t)$ modulo $N^{w-1}$, with $Q(t)=\sum_{x=1}^N tN/(tN+x^2)$. The lift computes every negative-power correction once this combination is supplied. Even the first sample modulo $N$ on semiprimes is enough to extract the two primes, so a factor-free calculation of that sample is already a substantial unresolved step.

The most direct summation target is [equation (3) of note 78](78-valuation-sum.md). Only the normalized residues modulo the primes of the remaining modulus matter, and the primes are unknown. The full-grid result in [note 79](79-endpoint-degree.md) restricts telescoping by low-degree rational functions. It leaves room for a method that uses only dyadic endpoints. In [note 80](80-quadratic-prefix.md) the real approximation is cheap, but reducing it modulo the input can erase both distinguishing bits. [Note 82](82-small-degrees.md) gives a short list of complete sums as another target. Its local interpolation in the position variable requires a supplied prime and work polynomial in its value.

One precise target is to test a grouped prefix coefficient in (2) of [note 76](76-prefix-rank.md) for zero at successive doublings through the first nonempty row. Cutting the row first preserves the prime labels. Repeated squaring modulo $X^s-1$ groups the entire row and loses the cut. Sampling the multiplication identity on small algebras also leaves ambiguity in the specified measurement model. The symbolic identity itself uniquely determines the row. Extracting the required part from that identity or from the circuit in polynomial time remains unresolved.

The two cycle calculations require an efficient way to keep the local information at a singularity. [Note 71](71-local-residue.md) needs one coefficient in the modular Laurent expansion. Taking the ordinary rational residue first gives an unusable $1/N$. [Note 72](72-cycle-threshold.md) needs the unit status of one trace after cancellation. Setting $N$ to zero in the matrix before taking its inverse destroys that calculation.

The deterministic short-period version asks for the parity of $\lfloor ax/D\rfloor$ over positions with prime gcd at $N^2$ and $cN^2$. [Note 69](69-prime-filter.md) uses $D=O(b^6)$. The obstacle is summing with the gcd filter over an exponentially long range. [Note 65](65-small-grid-factoring.md) gives alternatives with Jacobi weights or the parity of the number of prime factors. On distinct odd semiprimes, ordinary nonunits suffice deterministically. The fixed-position alternative in [note 62](62-jump-recovery.md) asks for the XOR of bit $2b+16$ of $ax$ with the Jacobi condition and longer periods.

One direct target is a way to certify the prime powers of an arbitrary input that remain outside the gcd in [note 56](56-square-offsets.md). A polynomial list of fixed candidate moduli can only contain polynomially many different primes. The checkable conditions proved so far leave large classes of inputs unresolved. On [the reflected family](58-lucas-blocks.md) the remaining prime support is explicit, yet a factor-free test for all higher contributions is still missing.

Another target is the comparison of $|S_N(a^2/4,1)|/\sqrt N$ to one, allowing either answer between $\exp(-1/32)$ and $\exp(1/32)$. [Note 49](49-loudness.md) gives the distribution of $a$ and a weaker correlation guarantee that would suffice. An efficient comparison procedure cannot assume the prime powers in its input. The large grid simulations and the precision check do use those powers to simulate the responses. The short-progression bound isolates one obstruction to generating them from the Salié expression.

Another specific target is to compute the parity of the number of $1\le y\le t$ with $y^2\equiv1\bmod N$, for odd $N$ and $t\le N/2$, using polynomially many bit operations. [Note 46](46-quadratic-digits.md) gives the exact numerator and length if approached through digit sums. The denominator is a cube in the same family for which the square is easy. [Notes 47](47-digit-complexity.md) and [48](48-stride-roots.md) explain why generalizing the input can make this question substantially more powerful. They do not prove hardness for the unit-step square-root-of-one prefix.

On semiprimes, knowing the factors makes every query easy by the local digit formula. Conversely the linear reduction needs only the decision bits to recover the factors. A successful general solution would therefore give a polynomial-time classical semiprime factoring algorithm. This equivalence is a test for circularity, not a proof that an algorithm is impossible.

In particular a proposed readout must explain how it obtains the local bits from $N$ without the factors, without an exponentially large search over candidate divisors or coefficient positions, and without a degree-sized table of residues. The interval test illustrates a case in which the obstruction disappears because every possible missing contribution must cross a short, known interval.

Two targets can now be stated more precisely. A solver for general moduli up to even a small fixed positive power of the input length would suffice by padding. A solver for balanced semiprimes must already handle the middle window, where each local term is a single quotient parity. Solving the final index alone would leave those inputs untouched.

The series route has an explicit cost parameter $D=\max(0,2^{b-2}-w)$ for the parity test. [The precision bound](15-precision-bound.md) proves that every successful rectangle of the present reduction requires $D>2^{b-3}$ when $N$ is a composite with least prime above 15 and is not a perfect power. The new symmetry calculation skips that many terms on a different family of rectangles. Their products can exceed the modulus many times. The example at 143 in note 14 shows how those extra products can change the answer.

The first unresolved grid in note 16 has 16 intervals on each axis. For targets congruent to $1$ or $7$ modulo 8, one additional bit suffices for the entire grid. [The inverse-carry calculation](18-inverse-carries.md) gives a first moment cheaply and shows exactly what it misses. Solving this grid alone would still leave the growing grids required for exact integer products.

One sufficient target is the single bit $\lfloor H_n(s,t)/2\rfloor\bmod2$ in [note 20](20-translated-halves.md). There are always $B/2$ odd inputs to this count, exponential in the length of the modulus. A general polynomial-time calculation of this bit would suffice via [note 21](21-ordinary-products.md). The direct tests enumerated the odd inputs and therefore do not supply that algorithm.

Alternatively, [note 22](22-moving-halves.md) shows that ordinary parity with an arbitrary input interval and a translated output half suffices. The [interpolation formula](23-interpolating-cuts.md) removes the output translation for some scales. An efficient unshifted test for arbitrary input intervals is still needed, as is a method for fine output resolution that avoids listing a growing family of tests.

The two weighted counts in [notes 24–26](26-contraction.md) bypass the moving interval altogether. They identify two specific sums for which a polynomial-time evaluation would suffice. Neither decoder solves the cost of producing its starting data. The cited general tensor bound already grows faster than any polynomial as a running-time guarantee and does not rule out a faster method for these particular networks.

The smallest observation needed in [note 28](28-disagreement.md) is a predicted parity of selected bits of one field element per mask. The number of masks and fields is polynomial. The challenge is to produce a sufficiently reliable signal for each integer without already knowing its prime divisors. The [bound on public labels](29-public-labels.md) gives an explicit way to test whether a proposed source of correlation is too limited in scope.

The [public training version](38-public-shift-readout.md) instead labels the exponents used to generate examples. One can measure its correlation without any hidden prime labels. A predictor with a guaranteed advantage and polynomial-time sampling would give a randomized algorithm under the stated hypotheses. A deterministic solution through this route would also need deterministic evaluation of the two averages. None of the current numerical checks supplies that predictor in polynomial time.

The [single-bit version](40-parity-readout.md) now asks for one fixed label on a single distribution per field. A candidate can be scored from public data before attempting a split. The remaining challenge is an efficient joint calculation on the base and the resulting point. The [rank bound](41-parity-rank.md) quantifies why learning only from one side, or retaining a small summary of it before observing the other, loses the signal.

The [scalar period method](42-ordinary-periods.md) gives a second route if one can generate a sufficiently large difference between nearby means. [Note 43](43-digit-orbits.md) guarantees a difference for a different observation. It asks for bit $k+1$ of an integer count over $4^k+2s$ digits of $c/N$ in base $N+a$, with a quadratic Boolean test on each digit. The description takes polynomial space. The missing algorithm must access that bit in time polynomial in $b$, even when $k$ is proportional to $b$.
