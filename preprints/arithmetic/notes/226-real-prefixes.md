# Measuring when a half changes a continued-fraction search

Research verification • 15 December 2026

[The rational-span test](225-rational-lift.md) lost its admissible rows as the input size rose. We changed the source of quadratic elements to the real continued fraction and compared each original search with a single additional pass of projective halves. The row generator is classical [continued-fraction factorization](https://www.jstor.org/stable/2005475). The comparison is about the operation in [note 223](223-dyadic-saturation.md).

## Protocol

For $b$ the bit length, put $L=b^2$. Take $8L$ steps on $\sqrt N$ with no multiplier. Use the recurrence of [note 217](217-convergents.md) and retain a row if $x_i$ is a unit modulo $N$ and $|q_i|$ has no prime factor above $L$. Keep only the first occurrence of each pair consisting of the smaller signed numerator residue and the signed norm. Parity includes the sign. Using the positive numerator residue for the gcd can exchange the two complementary divisors.

Record the first step where an ordinary binary dependency splits. Keep the prefix **strictly before** that row, or the whole list if there is no split. Within the prefix form a projective half of each of the first twelve basis dependencies, or all of them if fewer. At each dependency all requisite rows have already appeared. Assign the half that dependency's final step. Merge the new rows with the original prefix by step, originals first on ties, and repeat the parity calculation. Thus the recorded earlier split can be realized using just the data up to that point. A zero early step means no additional split in this prefix. We make no time advantage claim. Computing full convergents and half products costs extra work.

Every new norm is supported on the same primes. Indeed the content of the raw square of a primitive pair is a divisor of $2N$ and is coprime to $N$. The norms of the products before taking halves have only the eligible primes. The new norm has no additional possible prime except two, already included.

## Initial and disjoint controls

[The initial table](saturation-prefix.csv) gives 102 ordinary successes over 104 width trials and six over the nine section 217 inputs. A half reduced the first successful step in six width trials and two of the nine older cases. It converted no failure in this test. The two failures of the width trials are the **same product**, $93011=281\cdot331$. The twelve-prime imaginary calculation solved it. In the older cases the real prefix at 111, 120 and 127 bits contained no dependency eligible for halving. The earlier successes on those products used different budgets or additional residuals.

The original 104 trials contained 103 distinct products, three also present in section 224. [A separate set of 104](saturation-disjoint.csv) uses a different deterministic seed, removes duplicates, excludes the section 224 and section 217 products during generation, and was also checked for disjointness from the original width table after generation. All inputs are products of one prime congruent to one modulo four and one congruent to three modulo four. The prime widths range from 9 to 33 bits. This is a restricted input distribution.

| Method on the disjoint set | Inputs resolved |
|---|---:|
| Twelve-prime coordinate test |15|
| Repeated halves on the imaginary independent basis |16|
| Ordinary real continued-fraction search |103|
| Real search with one half pass |103|
| Real search followed on failure by the imaginary coordinate test |104|

The sole real failure, $18130439$, supplied only 15 retained rows. The imaginary coordinate calculation found 4129. Five real prefixes improved, including $11582991749788651$ where the step moved from 619 to 557. The combined calculation reproduced 3,224 masses. The table records both component results for every input so that overlap is visible. This finite comparison supplies no guarantee for greater widths or general inputs.
