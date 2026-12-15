# All square dependencies in a prescribed set of intervals

Research derivation • 15 December 2026

The [valuation search](213-valuation-search.md) discarded a mark as soon as a large prime appeared. Here large factors can remain completely unfactored. The search computes the **entire space of square products** in the selected list. It also computes every partition of the input obtainable by combining the corresponding signs, in the sense of their finest common refinement. The number of intervals needed for a split is a separate question. The larger controls and [note 215](215-private-primes.md) show why this distinction matters.

The underlying method is the classical quadratic sieve and congruences of squares. See [Pomerance's survey](https://www.ams.org/notices/199612/pomerance.pdf) and [Bernstein on coprime bases](https://cr.yp.to/lineartime/dcba-20040404.pdf). We use a simple gcd refinement, with no claim of a new general-purpose sieve or faster asymptotic implementation.

## 1. Eliminate the formal identities

Choose $h\ge1$ and positive $x$ near $\sqrt{hN}$. Keep $q=x^2-hN\ne0$ with $\gcd(x,N)=1$. Then $q$ is a unit modulo $N$. For the set of all retained rows consider the linear map over $\mathbb F_2$ sending a subset to the sign and prime-exponent parities of its product of $q$'s. Its kernel consists of the positive square products. The computation below does not require a list of all these primes.

First retain only one representative per rational number $x^2/h$. Indeed two such rows have ratio $(x'/x)^2$ as rational functions of a variable in place of $N$. The pair gives a square product with the same sign at all primes of $N$, so removing the duplicate cannot change the partition obtained below. Conversely a square product of the linear polynomials $x^2-hT$ in $\mathbb Q(T)$ must contain every distinct root an even number of times, by its order of vanishing. This removes exactly the dependencies that are square identities before substitution.

## 2. Private factors, then shared factors

Use a small prime threshold $L$. Strip all prime powers through $L$ from each absolute value, keeping their parities and the sign. Call the remaining integer $R_i$. Let $P=\prod_i R_i$. Compute
$$
       g_i=\gcd(R_i,(P\bmod R_i^2)/R_i)=\gcd(R_i,\prod_{j\ne i}R_j)
$$
by a product tree and reductions down the tree. From a copy $c_i$ of $R_i$, repeatedly divide by $\gcd(c_i,g_i)$ until this gcd is one. Then $c_i$ contains precisely the full powers private to this row. If $c_i$ is not a square, delete the row. It must have zero coordinate in every kernel vector. Otherwise remove the square $c_i$ from the residual for parity purposes. Repeat after any row deletion. In particular if a partner is deleted, its previously shared factor must be reconsidered. Ignoring this update produced a false dependency in an early test at 1,397,537. The corrected procedure was rerun on the full set.

For surviving residuals maintain entries $(a,v)$ where $a$ is a positive integer and $v$ a binary vector of rows. The product of the $a$'s whose mask contains a given row represents its residual up to a rational square. Start each residual with its own singleton mask. Ignore squares and zero masks. Merge identical integers by XOR of masks. If two entries share $g=\gcd(a,b)>1$, replace them by
$$
               (g,v+w),\qquad (a/g,v),\qquad (b/g,w).
$$
This preserves the invariant and decreases the product of all stored integers by at least two. Thus a polynomial number of refinements suffices even with a naive search for collisions. At termination the nonsquare entries are pairwise coprime. The exponent of each entry in a selected product must be even, since it has a prime of odd valuation in no other entry. Conversely these parities suffice. Concatenate those masks with the small prime and sign masks and use ordinary binary elimination. The cutoff affects the cost of this calculation. It cannot change the mathematical kernel on the fixed list.

## 3. All splits from a basis

For each binary kernel vector $v$ set
$$
            z_v=\left(\prod_{v_i=1}x_i\right)\left(\sqrt{\prod_{v_i=1}q_i}\right)^{-1}
                           \pmod N ,
$$
where the numerator is the product of all selected $x_i$ and the inverse is that of the positive square root. We have $z_v^2=1$. Each odd prime power of $N$ therefore sees $+1$ or $-1$. Intersect the blocks accumulated so far with $\gcd(z_v-1,N)$ and its complement.

A detail about signs is essential. For two subsets, cancelling common indices removes factors $x_i^2$ in the numerator and $|q_i|$ in the denominator. The quotient is a global sign since $x_i^2=q_i\bmod N$. Hence $v\mapsto z_v$ is a homomorphism **modulo the common sign**. If two prime powers have equal signs for each basis vector, they have equal signs for every vector. Conversely a difference in one basis vector distinguishes them. Thus the partition from a basis already uses the full kernel. Exhaustively combining basis vectors cannot split a surviving block.

When every block is verified as a single prime power, obtain $H_z$ by the prime labels of [note 196](196-interval-masses.md). We do not infer the prime labels of a residual composite block merely from its product. The entire search up to a polynomial number of polynomial-size intervals is polynomial in the bit length and includes a verifiable failure outcome.

## 4. Measurements

[The 24 original controls](square-kernel.csv) used the input alone to select the intervals, compute the relations, recover the prime-power blocks and calculate all 744 masses. Every mass digest matched [the first 14](aligned-masses.csv) and [the next ten](aligned-large.csv). The combined grids contained 142,046 distinct rows after removing 27,112 formal duplicates. The full kernels had dimension 1,518 in total, versus 837 using only completely smooth rows on the same grids. A basis yielded 911 proper gcds, which can include many repetitions of the same partition.

At $3134005227317570298799$ the final search combined 12 intervals of length 5,184. Removing 15,727 duplicates left 46,481 rows. The 324 completely smooth rows had zero kernel. Global refinement retained 1,024 candidates and obtained a kernel of dimension 143 with 70 splitting basis vectors. An initial version that combined large factors only within each interval needed 16 intervals. On that older 16-interval schedule the smooth-only calculation **before duplicate removal** had 233 dependencies, none splitting. These figures refer to different lists.

[The fresh stress test](square-kernel-stress.csv) fixed 12 intervals per input, with distinct squarefree multipliers. Only the first two inputs, of 63 and 72 bits, split. Their 62 grouped products passed. Each of the seven inputs from 79 to 127 bits had zero kernel. The empty mass list on a failed row is explicitly recorded with answer count zero. [Independent factorization of the collected values](square-kernel-ranks.csv) confirmed every kernel dimension across 1,172,186 distinct rows on the 33 inputs. That reference calculation took place after the grids had been selected. The last grid contained 193,548 rows. Of these, 193,032 had a prime larger than the interval length occurring to odd power in that row and to even power, possibly zero, in every other row.

A change of elimination strategy or better guesses about the unknown signs cannot rescue a zero kernel on a fixed grid. The next question is which new rows can avoid this failure. [Note 215](215-private-primes.md) proves that widening this particular family by any fixed polynomial in the bit length will eventually fail for almost all inputs.
