# Two missed splits in a fixed list

Research verification • 15 December 2026

Consider the imaginary quadratic rows $u_j=2j+\sqrt{-N}$ for $1\le j\le48$. Use primitive pairs at every multiplication, with the first coordinate positive. For the inputs below all first coordinates are units. We checked the entire norm parity kernel by [gcd refinement](214-square-kernel.md) and independently by factoring the original norms.

## 1. A worked certificate at 21,691

The only nonempty subset giving a positive square product has indices
$$
                    14,15,26,33,42,44,45,47.
$$
In the projective group of [note 223](223-dyadic-saturation.md) their product is $(409664603,-510324)$, with positive norm root $416502205$. The gcd of the first coordinate minus that root with $N$ is one. The kernel has dimension one, so no choice of the original square products can improve this outcome.

Subtract the norm root from the first coordinate and normalize both entries. The result is $(1849,138)$. Its projective square is the preceding pair. Replace row 47 by this half. The rows indexed by
$$
                       9,16,28,33,43,44,47
$$
now give $(3543333,-20564)$ with positive norm root $4661315$. The gcd is 199. Thus $21691=109\cdot199$.

At $N=33899$ the first kernel is also one-dimensional. Rows $2,23,36,37$ give $(837203,-7428)$ with root $1603525$ and gcd one. Replace row 37 by $(619,6)$. Rows $19,37,38$ now give $(7339,20)$ with root $8211$, revealing $109$ and $311$.

## 2. Fixed sample

[The paired search](saturation-box.csv) uses all 1,485 products of two distinct primes in $[101,419)$. Each input had both the 48 imaginary rows above and a real list consisting of the unit numerators among the first twelve convergents of $\sqrt N$. The test stops after obtaining a split. Every initial dimension was rechecked from a separate prime factorization of the auxiliary norms.

| Rows | Initial zero kernel | Initial split | Additional split | Still unsplit |
|---|---:|---:|---:|---:|
| Imaginary |803|675|2|808|
| Real |76|984|0|501|

The run replaced the highest-index row of each zero-sign dependency by its half simultaneously. The binary dependencies were produced in increasing last-index order. Each has that index and a subset of earlier independent pivots. Thus each removed row can be reconstructed from the replacements and the retained rows. A stop when all halves already occurred is valid because the generated subgroups are nested. A depth cap of five passes was allowed and none of the searches ended on that cap. Neither a large kernel nor many trivial signs guarantee a useful half. The gain here is small and the two examples were identified during exploration of this same set.

[Note 225](225-rational-lift.md) changes the choice of rows. [Note 226](226-real-prefixes.md) compares the earliest useful continued-fraction prefixes on larger inputs.
