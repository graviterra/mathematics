# When a six-site measurement forces a binary ring

[**Download the 471-module reproduction archive**](reproduction.zip) · [Binary ring study](../)

[Lean entry point](../lean/TetraStereo/Combinatorics/FourLawWResults.lean) · [Finite proofs by calculation](EXAMPLES.md) · [Recorded output](examples.log) · [Verification](REPLAY.md)

**The unrestricted prime upper bound of six is open.** There is now an exact characterization of success for the quadratic decoder in terms of a sequence of real numbers. There is also an exact alternative to success involving signed combinations of other presentations. These are theorems in Lean. The numerical instances and the rank decomposition below have a separate status. They have been checked with exact arithmetic outside Lean.

## What the two exceptional configurations share

Use the minority color for the marked sites, with coordinates modulo the prime. The 17-site exception marks {2,3,4,5,7,9,10,11}. The 19-site exception marks {0,1,2,5,7,8,9,11,14}. They came from an earlier finite scan of a sufficient rank inequality, which failed on these two inputs. Both words have one fewer marked site than unmarked sites and have trivial affine stabilizer.

Measure pair overlap at nonzero offsets, in powers of a generator of the multiplicative group. Opposite steps give the same answer, so keep half the entries. The resulting sequences are

| p | Generator | Pair overlaps | Missing modes |
|---:|---:|---|---|
| 17 | 3 | 5, 3, 3, 3, 3, 3, 5, 3 | Both characters of order 4 |
| 19 | 2 | 4, 4, 3, 3, 4, 5, 5, 4, 4 | Both characters of order 3 |

A polynomial with these coefficients has greatest common divisor X²+1 or X²+X+1, respectively, with X^((p−1)/2)−1. This accounts for two missing directions among translation-invariant quadratic measurements. Two control rings have precisely these same missing modes and pass the earlier test.

### The additional loss

Form the matrix with rows indexed by distinct affine presentations, columns indexed by unordered site pairs and entries indicating whether both sites are marked. The global rank includes constant and linear tests, because summing the pair entries through one marked site gives k−1 at that site. Restrict to rows containing zero to obtain the rooted rank. Here k is the number of marks.

| p | Word | Pair columns | Global rank | Rooted rank | Rooted presentations |
|---:|---|---:|---:|---:|---:|
| 17 | Exception | 136 | 118 | 99 | 128 |
| 17 | Control | 136 | 134 | 118 | 128 |
| 19 | Exception | 171 | 151 | 131 | 162 |
| 19 | Control | 171 | 169 | 151 | 162 |

The 17-site control marks {0,1,2,3,4,6,8,12}. The 19-site control marks {0,1,2,3,4,5,7,11,13}.

**Each exception loses exactly one extra dimension at every nonzero additive frequency.** To see this, separate the pair columns into (p−1)/2 translation cycles indexed by unsigned separation. Each cycle supplies one column at every additive frequency. Evaluation on the full orbit commutes with translation. At frequency zero the image consists of shifts of the pair overlap sequence, of rank (p−1)/2−2. All other frequencies have equal rank, since multiplication by a unit permutes them transitively and permutes both the rows and the columns. Subtract the zero-frequency rank from the global rank and divide by p−1. This gives 7 instead of 8 for the 17-site exception, and 8 instead of 9 for the 19-site one. The controls retain all these dimensions.

Rooting removes the p−1 independent functions (1−x₀)xᵢ for i ≠ 0. The calculation verifies independence by testing the presentations without a mark at zero. The controls lose exactly those functions. The exceptions lose a further three and two dimensions respectively. This accounts for the rank shortfall. It does not explain why those dependencies arise for these particular sets.

## What is observable

The [six-site parity table](../lean/TetraStereo/Combinatorics/FourParity.lean) counts odd parity over all starts and all steps, including zero, for every six-offset list beginning at zero. Repeated offsets are permitted. Equivalence allows translation, an invertible change of step and a global exchange of colors. Six is the arity of each reading. The table may have many readings. The earlier [decoder](../lean/TetraStereo/Combinatorics/FourLawUExecute.lean) takes this table alone.

Fix a color orientation. Let B be the distinct affine presentations with a mark at zero, N their number and d(b,z) the number of marks of b absent from z. For each b in B define the score

    S_b(f) = Σ_z (1−d(b,z)) f(z)².

A witness is a polynomial f of degree at most two in the bits with positive score. Every competitor differs by at least one missing mark. Only b can add a positive term. The [transfer theorem](../lean/TetraStereo/Combinatorics/FourLawVWeighted.lean) proves that a witness forces recovery from the six-site table. The converse for recovery by arbitrary methods remains unknown.

## A prescribed correction finds every available witness

Let P project orthogonally onto the restrictions of all quadratics to B. Use the unnormalized sum inner product. For each b start with the row f₀ = P(b,·). With t > 0 and t(k−2) ≤ 1, iterate

    fⱼ₊₁ = P[(1+t(1−d(b,·))) fⱼ].

The weight is nonnegative because the root is marked in both presentations. Each step uses the same quadratic space. The [score improvement](../lean/TetraStereo/Combinatorics/FourLawWRise.lean) is

    S_b(fⱼ₊₁) ≥ S_b(fⱼ) + ‖fⱼ₊₁−fⱼ‖² / t.

Using t = 1/(k−2) on the two exceptions gives the following exact comparisons, displayed as rounded values. The minima are over all rooted presentations. The test checks all marked starts. Multiplicative rescaling permutes the rooted presentations and preserves distances and the quadratic space.

| p | Minimum initial score | Minimum guaranteed after one correction | Minimum actual after one correction |
|---:|---:|---:|---:|
| 17 | −0.069898 | 0.022964 | 0.068992 |
| 19 | 0.058995 | 0.099297 | 0.120542 |

The 17-site ring initially fails at two of its eight possible marked origins, prior to rescaling. One correction makes every score positive on both rings.

**The fixed starting row is sufficient for any target that any quadratic can force.** The [growth proof](../lean/TetraStereo/Combinatorics/FourLawWOrbit.lean) starts from an arbitrary successful polynomial. Its positive score makes its norm grow at a geometric rate. The score can only come from the target, and self-adjointness transfers a bound on the target value to the norm of the orbit of the prescribed starting row. This row must therefore have unbounded iterates. If all of its scores were nonpositive, the norms could only decrease. The contradiction gives the [fixed-seed theorem](../lean/TetraStereo/Combinatorics/FourLawWReturn.lean).

## An exact test in one sequence

For this comparison fix t = 1/p, which works for both colors. Write T_b for the update above and define

    Rⱼ(x) = Σ_b (T_b^(2j) P(b,·))(b) = Σ_b ‖T_b^j P(b,·)‖²
    Jⱼ(x) = Rⱼ(x) + Rⱼ(flip x).

The first value J₀ is the sum of the two quadratic ranks. The [classification](../lean/TetraStereo/Combinatorics/FourLawWResults.lean) and [log-convexity proof](../lean/TetraStereo/Combinatorics/FourLawWConvex.lean) give the following conclusions at every prime length.

* If the decoder fails, J is nonincreasing.
* If the decoder succeeds, J is unbounded and eventually strictly increasing.
* Jⱼ₊₁² ≤ Jⱼ Jⱼ₊₂. Once a strict increase appears, all later steps strictly increase.
* Any strict increase proves reconstruction. A decrease at a finite step leaves reconstruction undecided.

The sequence is computed on a supplied source word. This is a criterion for analyzing the decoder. It does not replace the table-only algorithm, and there is no polynomial bound here on the waiting time for a rise.

### A delayed rise at length 29

Mark {0,1,2,3,4,5,6,8}. The two ranks are 224 and 378. The first value is 602. The exact enclosure in the examples gives J₁ < 601.81. Yet J₁₅ ≥ 224(30/29)^30 > 602. The minority quadratic matrix has full row rank, so its projection is the identity and its contribution alone proves the latter inequality.

Here is why a numerical proposal suffices for the enclosure. Let M be the incidence matrix and V = MY a rational candidate for its orthogonal projection P. Every column of V lies in the range of P. Consequently

    ‖P−V‖²_F = rank(M) − 2 tr(V) + ‖V‖²_F.

The script replaces the rank by the smaller matrix dimension, an integer upper bound. Exact integer arithmetic shows the right side with this replacement is below 10^−8. The rank must attain the bound, since a shortfall of one would give a negative squared norm. The Frobenius error is below 10^−4.

For the majority, dropping the final orthogonal projection can only increase the squared norm. The entrywise weights are at most 30/29, so the norm of the weighted approximation differs by less than (30/29)10^−4. The script bounds that approximate norm by 25 and the combined squared estimate before the error allowance by 601.8. The allowance is below 0.01. The floating-point proposal may vary across machines. Only the exact integer bounds enter this conclusion.

## An obstruction with no search over candidate polynomials

Let w_z = max(0,d(b,z)−1). The target has **no** successful quadratic if and only if there are real numbers h_z such that

    Σ_z w_z h_z² ≤ 1
    Σ_z w_z h_z m(z) = m(b)    for every constant, single bit and pair product m.

The signed weights w_z h_z reproduce the observations of b using other presentations. Neither the target nor its one-exchange neighbors can contribute. Cauchy–Schwarz rules out any positive score. For the converse, project the weighted constant vector orthogonally away from the space of weighted quadratics vanishing at b. The residual supplies the minimum penalty with f(b)=1. Normalizing it when this penalty is at least one gives the obstruction. The proof includes singular matrices. See the [optimization proof](../lean/TetraStereo/Combinatorics/FourLawWOptimal.lean) and [pair formulation](../lean/TetraStereo/Combinatorics/FourLawWPairs.lean).

**A fixed color orientation can fail everywhere.** On the 19-site ring with every site marked except {0,1,2,5,8}, the script verifies all 14 marked origins and their rescalings, covering 252 rooted presentations. The largest obstruction cost is below 0.911. Every certificate is checked on all pairs, repeated sites and the constant after clearing denominators. Changing colors gives five marks, which the previous [five-mark theorem](../lean/TetraStereo/Combinatorics/FourLawUMultiplicity.lean) covers at every prime length. This counterexample to fixed-color recovery by the quadratic test does not contradict the six-site conjecture.

## Stronger bounds and the remaining problem

Write r for the full quadratic rank, s for the size of any orthonormal family of linear tests, and U₂ and U₁ for the respective sums of compressed site variances defined in the [uncertainty theorem](../lean/TetraStereo/Combinatorics/FourLawUScore.lean). For s > 0, failure implies

    U₂ > r,    U₁ > s,    (U₂−r)(U₁−s) ≥ s².

For each target, perturb its projection row by a multiple of the linear kernel row. Multiplication of a linear test by the margin is quadratic. The full quadratic kernel reproduces that product exactly. The cross term summed over targets is therefore twice the perturbation coefficient times s. Requiring the resulting quadratic expression to be nonpositive for all coefficients gives the [product inequality](../lean/TetraStereo/Combinatorics/FourLawWProduct.lean).

For a nonempty rooted family, equality U₂ = r now suffices for success when the quadratic basis is complete. Likewise the former rank comparison C(N−r) < r can include equality, with C = (k−1)(p−k)/(p−1). For C > 1 a [sharper sufficient bound](../lean/TetraStereo/Combinatorics/FourLawWSharper.lean) is

    C(N−r) < r + s/(C−1).

The unresolved implication is that no binary word of prime length has signed reproductions at **every** root in **both** colors. Equivalently, one would need to show that J rises somewhere for each word. That would close this route to six. A failure of this route alone would still leave the universal six-site question open.
