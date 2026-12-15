# 020 · Arithmetic reconstruction under symmetry

**Can a measurement pick out one prime if every reading mixes three of them?** Here are seven readings from the integer $N=1\,611\,580\,399$. Each reading is a product of three different primes. The three digits in the first column tell us which test was used.

[Illustrated guide](../../ARITHMETIC.pdf) · [Research notes](../../preprints/arithmetic/) · [Offline package](../../verification/packages/arithmetic.zip) · [Checks and limits](../../verification/#check-the-arithmetic-in-family-020)

## Try it with a calculator

Multiply the readings with an even number of ones in their test, and include $N$ once. Divide by the product of the remaining readings.

| Test | Reading | Where it goes |
|---|---:|---|
| 001 | 9,361 | Denominator |
| 010 | 8,569 | Denominator |
| 011 | 2,431 | Numerator |
| 100 | 9,139 | Denominator |
| 101 | 25,789 | Numerator |
| 110 | 7,429 | Numerator |
| 111 | 12,259 | Denominator |

$$
\frac{1\,611\,580\,399\cdot 2431\cdot 25789\cdot 7429}
{9361\cdot 8569\cdot 9139\cdot 12259}=83\,521=17^4.
$$

The fourth root gives **17**. Changing which tests go into the numerator targets a different prime.

## Why the other six primes cancel

Give each prime three bits. For each of the moduli 3, 5 and 7, write 0 if the prime is a square modulo that number and 1 otherwise. The prime factors here have all seven nonzero labels.

| Prime | 11 | 13 | 17 | 19 | 23 | 37 | 41 |
|---|---|---|---|---|---|---|---|
| Label | 100 | 011 | 111 | 001 | 110 | 010 | 101 |

A test keeps a prime if its label and the test have ones in common in an even number of positions. For example, test 011 keeps $11,13,17$, whose product is 2,431. Test 000 keeps everything and gives $N$.

The label of 17 is 111, so all four tests that keep it have even parity. For any other label, keeping that prime and having even parity are two independent binary equations. Exactly two of its four appearances lie on each side. Its contribution cancels.

In the [general calculation](../../preprints/arithmetic/notes/196-interval-masses.md), subtracting the overall average of the logarithms from a restricted average isolates all the prime powers whose nonzero labels lie on one line. A zero label belongs to every test and cancels. If two primes share a line they can remain tied. In [a recorded example](../../preprints/arithmetic/notes/202-period-parity.md), 281 and 283 agree on all 31 directions tested. A different measurement separates them.

## Which parts are proved in Lean?

[The proof guide](../../formalizations/arithmetic/) covers the binomial divisibility bits, the odd-divisor decoder, these seven fourth powers and the general reconstruction theorem. For positive integer weights, two complete tables coincide exactly when their totals and the products on every nonzero direction agree. A zero **weight** can defeat this converse. Zero **labels** are allowed.

Three related studies vary which information is available.

- [008](../008/ARITHMETIC.md) asks what survives if only correlations are observed. Pair measurements recover positive line weights. A shifted example needs four-point measurements to locate the shift.
- [011](../011/ARITHMETIC.md) shows how 11 readings recover the 31 directional products of note 196 by grouping prime powers that answer every test alike.
- [018](../018/ARITHMETIC.md) replaces the individual prime powers by equal weights. A table of products of ring counts then determines the multiplicity of each direction under a specified transfer rule.

## What would it take to start with the integer alone?

The table supplies information about the factors. Even a single reading here already gives a proper divisor. The calculation explains how to isolate a particular prime **given these readings**. Producing enough informative readings cheaply from an arbitrary integer remains open.

- [Note 02](../../preprints/arithmetic/notes/02-linear-reduction.md) recovers a factor of a product of two distinct odd primes using at most nine times the input bit length in yes/no answers about binomial coefficients.
- [Note 203](../../preprints/arithmetic/notes/203-aligned-masses.md) adapts Harvey's method to calculate grouped products from the integer. [Note 293](../../preprints/arithmetic/notes/293-mean-batches.md) gives a separate average-cost argument building on Mulder and Hittmeir. The latter fixes one prime and draws a second uniformly from the other primes of the same bit length. Both stated bounds are exponential in the input bit length.
- [The trial record](../../preprints/arithmetic/notes/138-blind-trials.md) shows why success on deliberately structured inputs needs a comparison with ordinary random products.

**Next question.** Can we compute the difference of the two averages in polynomial time without first computing the entire table or finding a factor? [The cancellation theorem](../../preprints/arithmetic/notes/194-direction-contrast.md) shows which contributions disappear and gives sufficient conditions for recovery.

[When a musical ambiguity becomes a measuring tool](../008/) · [What a count can recover](../018/) · [All families](../../CONTENTS.md) · [Evidence standards](../../METHODOLOGY.md)
