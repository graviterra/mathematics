# Which readings came from the same prime?

**Eleven exact readings on pairs of coordinates recover all 31 directional products in the three-coordinate experiment of [arithmetic note 196](../../preprints/arithmetic/notes/196-interval-masses.md).** Eleven is optimal for a fixed list of homogeneous linear zero tests on at most two coordinates that must distinguish every possible vector up to scale. The proof relies on keeping the identity of each witness through every intersection.

## Three true pairs and a false triple

In [Family 011](README.md) the equations $x=y$, $y=0$ and $x=1$ have solutions in pairs. The [Lean example](../../formalizations/lean/TetraStereo/Combinatorics/UniversalJoin.lean#L355) rejects their conjunction. [Arithmetic note 01](../../preprints/arithmetic/notes/01-signatures.md) needs the same distinction. A negative selected-product answer requires **one prime** missing every selected position. On a squarefree semiprime the [two-position test](../../preprints/arithmetic/notes/02-linear-reduction.md) asks whether two sets of missing primes have empty intersection.

Here is a failure with actual directional products. Use the discrete logarithms modulo $11,31,41$ to bases $2,3,6$, respectively, reduced modulo 5. Write $L(p)$ for this triple. For $N=1\,394\,873$ the three prime factors give

| $p$ | $L(p)$ | Coordinates zero |
|---:|:---:|:---:|
| 67 | $(0,0,2)$ | 1, 2 |
| 109 | $(0,1,0)$ | 1, 3 |
| 191 | $(2,0,0)$ | 2, 3 |

The products of primes with each coordinate zero are $7303,12797,20819$. Their pairwise gcds are $67,109,191$. Their joint gcd is 1. Recording only whether a pair has a witness would lose the distinction.

## Keep the prime powers together

Let $N>1$. Give each prime $p\mid N$ a vector $L(p)\in\mathbb F_\ell^d$ for a prime $\ell$. A reading in direction $z$ supplies the integer

$$
H_z=\prod_{p^e\parallel N,\ z\cdot L(p)=0}p^e.
$$

Use the label of the prime even when $\ell\mid e$. A reading includes the whole power or none of it. Start with the block $N$. At every reading replace each current block $B$ by $g=\gcd(B,H_z)$ and $B/g$, dropping ones. Induction shows that the blocks group exactly the prime powers with identical answers so far. There are at most $\lfloor\log_2 N\rfloor$ blocks. The decoder needs no prime list.

This gives a direct instance of [the common assignment theorem](../../formalizations/lean/TetraStereo/Combinatorics/UniversalJoin.lean#L351). For each required hit use the equation

$$
\prod_{B\mid H_z}(t-B)=0,
$$

where the product runs over **final blocks** dividing $H_z$ and an empty product is 1. For a miss use the other blocks. One real $t$ satisfies all these equations exactly when one prime meets all the requirements. The [partial elimination theorem](../../formalizations/lean/TetraStereo/Combinatorics/UniversalJoin.lean#L296) explains why the same $t$ must be retained until its conditions are joined.

A separating list gives distinct hit patterns to zero and to every line of nonzero labels. Its blocks therefore give the product on each occupied line and the separate product at zero. For any new $z$, multiply the blocks whose labels are perpendicular to $z$. Zero contributes to every such product and cancels in the contrast of log masses. This is the [weighted contrast](../../preprints/arithmetic/notes/194-direction-contrast.md) when $\ell$ exceeds all multiplicities. Primes on one line can remain together.

## The eleven readings

For coordinates $i<j$ test $x_j=a x_i$ on a label $x$. Write down the corresponding $H_z$ for each multiplier $a$ in the table. The last column gives a second worked input using the same logarithms.

| Pair | Multipliers in order | Readings at $N=91$ |
|:---:|:---:|:---:|
| 1, 2 | $1,2,3,4$ | $13,1,1,7$ |
| 2, 3 | $1,2,3,4$ | $13,1,7,1$ |
| 1, 3 | $2,3,4$ | $7,1,1$ |

On a full list of nonzero multipliers, all hits mean both coordinates vanish. One hit gives two nonzero coordinates and their ratio. No hits mean exactly one vanishes. The first two lists determine which coordinates are nonzero unless both lists have no hits. Then the support is either $\{2\}$ or $\{1,3\}$. The third list gives three hits in the first case and at most one in the second. With the support known, a missing ratio between nonzero entries must be 1. The argument works for every $\ell\ge5$, using $3\ell-4$ tests.

Lean checks [the separation of triples](../../formalizations/lean/TetraStereo/Combinatorics/ArithmeticSparse.lean#L123) whenever there are two distinct nonzero multipliers other than 1. It assumes the answers for each test refer to the same label. The block refinement above is the written argument that supplies this condition.

For $91$ the two blocks are $7$ and $13$, with normalized labels $(1,4,2)$ and $(1,1,1)$. For example $z=(1,2,3)$ annihilates the first alone, so the new reading is $7$.

## Sharp count in any dimension

Assume $d\ge3$. Among fixed lists of homogeneous linear zero tests using at most two coordinates, the minimum separating size for odd prime $\ell$ is

$$
 (\ell-2)\binom d2+\left\lceil d/2\right\rceil
 +[\ell=3\ \text{and}\ d\in\{3,4\}].
$$

At $\ell=2$ the answer is $d$ by the $2^d$ possible labels and the $d$ individual coordinate tests.
For completeness, one coordinate takes one test. In two dimensions there are $\ell+1$ lines and each test hits just one. To leave at most one line untested requires $\ell$ tests, which suffice since the zero vector hits them all.

**Lower bound.** On each pair, labels nonzero exactly there have $\ell-1$ possible ratios. Every test outside that pair is constant on these labels. Each ratio test distinguishes just one ratio, so at least $\ell-2$ are necessary on every pair. Call a pair full if it tests all $\ell-1$.

Each coordinate needs its own zero test or an incident full pair. Otherwise set that coordinate to 1 and choose every other coordinate nonzero to realize the omitted ratio on its pair with the chosen coordinate. Changing the chosen coordinate to zero leaves all tests unchanged. Thus at least $\lceil d/2\rceil$ additional tests are needed.

**Construction for $d\ge4$.** Match consecutive coordinates into full pairs $(1,2),(3,4),\ldots$. Call their first endpoints $X$ and their second endpoints $Y$. Test the leftover coordinate alone if $d$ is odd. On every other pair omit ratio 1, except between two members of $X$ where we omit ratio 2. For $d=4,\ell=3$ add the individual test on coordinate 1.

Suppose two labels give identical answers. A full pair can disagree on support only by interchanging a zero and a nonzero. If that happens, every outside coordinate must be nonzero in at least one label. A common zero would distinguish the swap through any tested multiplier to a swapped endpoint. A second full pair nonzero in both labels is also impossible. In the label where the swapped $X$ endpoint is nonzero, comparison with it forces the second pair's entries to differ, since the omitted ratios are 2 and 1. In the other label comparison with the swapped $Y$ endpoint forces them equal. The second full pair detects that difference.

Hence **every** matched pair must swap. This contradicts the extra individual test when present. For $\ell\ge5$, any two positions nonzero in the first label and zero in the second would need to satisfy at least two different ratios simultaneously. For $\ell=3$ there are two remaining cases.

* In odd dimension the leftover coordinate is nonzero in both labels. Normalize it to 1. Every other nonzero entry must equal 1 by comparison with it. Choose a label with a nonzero $Y$ endpoint and any other nonzero matched entry. Their ratio 1 is omitted, so the tested ratio 2 fails there and holds on the two zeros of the other label.
* In even dimension at least six, some label has two nonzero $Y$ endpoints and a third nonzero entry. Each of their three pairs tests ratio 2 and must hit, since all three positions vanish in the other label. Three pairwise distinct nonzero field elements would be required.

Thus support agrees, and each ratio of nonzero entries follows from its list.

**Small exceptions.** For $\ell=3,d=3$ the five-test budget allows two full pairs forming a path, or a full pair and a test on the third coordinate. In the path, a label supported at the middle agrees with one supported on the ends satisfying their single tested ratio. In the second case set the third coordinate to 1 in both labels. Choose opposite supports on the full pair, making each nonzero entry realize its omitted ratio to the third coordinate. Again the answers agree. All six ratio tests suffice because the three pairwise counts of nonzero entries determine the individual counts. At $d=4,\ell=3$ eight tests force two disjoint full pairs. Choose one endpoint in each for the first support and the opposite two for the second. On each support satisfy its single tested ratio. This gives identical answers and proves the last extra test necessary.

**Decoding cost.** Try zero, then each possible nonzero coordinate normalized to 1. Each other coordinate has at most two candidates after comparison to this one, since at most one nonzero ratio was omitted. Encode each choice by a bit. Every forbidden pair of choices gives a clause with two literals. Solving these Boolean constraints takes polynomial time in $d$ and $\ell$, even when listing all directions would be exponential in $d$.

## Checks and scope

* At $d=3,\ell=5$, enumerate the zero label and the 31 vectors whose first nonzero entry is 1. Take the same 31 vectors as potential tests and keep the 15 with at most two nonzero entries. Count subsets whose hit patterns on the 32 labels are all distinct. Python 3.14.4 gave zero of 3,003 ten-test subsets and 12 of 1,365 eleven-test subsets.
* For each of the 14 integers in [the interval table](../../preprints/arithmetic/notes/interval-masses.csv), trial division supplied only the eleven readings above via the prime-label formula. The block decoder reconstructed all 31 masses per integer. In the [replay order for notes 195–197](../../preprints/arithmetic/notes/REPLAY.md), sort the normalized directions lexicographically, encode the mass list with Python's decimal list representation and hash the UTF-8 bytes with SHA-256. All 14 digests matched, including the inputs containing the zero-labelled prime 683.

The bound counts exact integer readings. Its lower bound concerns arbitrary labels and fixed tests of the stated width. The cost of obtaining the readings from $N$ remains separate. For public additive labels of odd prime order, [note 270](../../preprints/arithmetic/notes/270-one-contrast.md) gives one divisor sum per reading. The argument here supplies no faster evaluation of that sum. The optimal count in general dimension is a written proof. The [offline checker](../../verification/#check-the-arithmetic-in-family-020) repeats the five-element field checks and reconstructs all 14 tables.

[Family 011](README.md) · [Family 020](../020/) · [Methods](../../METHODOLOGY.md)
