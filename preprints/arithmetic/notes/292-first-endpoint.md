# What survives at the first endpoint

Research derivation and finite checks • 15 December 2026

Write $E,C,\eta,a(d),B_d$ as in [note 289](289-short-prefixes.md) with the same promise and at least two distinct prime divisors. We would like to ask for nonunit parities only below $N/E$, for every auxiliary modulus. The signed distribution can fail to be identifiable from this one array and the public modular data. There are two reasons to investigate further. The layer algorithm only needs a projection that combines opposite residues in the odd coordinate. Also, the part of the array discarded by the cyclotomic reduction has an exact interpretation.

## 1. What the discarded component remembers

**Theorem.** For any power of two $K\ge2$, ordinary nonunit parities in each residue class modulo $K$ below $N/E$ determine the full array
$$
             D(V)=\sum_{d\mid\operatorname{rad}N} V^{B_d}
                           \pmod {V^K-1,\ 2}.                      \tag{1}
$$
Only the binary coordinate appears here. This is the sum of each row across the odd coordinate of the table in note 289. At an odd auxiliary modulus $q$, summing the original parity cells over their $q$ coordinate obtains the data used by this theorem. In the notation of note 289, it evaluates at $Y=1$, a point excluded by reduction modulo $1+Y+\cdots+Y^{q-1}$.

Complement to unit counts, apply the sign $\eta$ to the indices and let $P(V)$ be their polynomial. Write $\delta=1+V$. We work first in binary formal series at $V=1$. For $B=B_d$ and $a=C-EB$ the contribution in the endpoint identity at $j=1$ is
$$
                  \frac{V^a(1+V^B)}{1+V^a}.
$$
This is a finite Laurent sum because $a\mid B$. The sign corrections cancel as in note 289. Here it would be incorrect to invert $1+V^a$ modulo $V^K-1$. Instead multiply the entire measurement by $1+V^C$. For one term the resulting series is
$$
  V^C \sum_{h\ge0}
       \frac{(1+V^B)^{1+Eh}}{(1+V^C)^h}.                          \tag{2}
$$
Indeed $V^{EB}+V^C=(1+V^C)+(1+V^B)^E$. Since $C$ is odd the valuation of $1+V^C$ is one. The $h$-th term has valuation at least $1+(E-1)h$. Thus only finitely many terms matter at each precision.

The $h=0$ term summed over all divisors is $V^C D(V)$ since the number of squarefree divisors is even. At degree $n<K$, every $h>0$ term uses only coefficients of $D$ at degrees **strictly below** $n$ in $\delta$. Here are the details. Put $U=1+V^B$. To contribute at degree $n$, a term from $U(U^h)^E$ must have degrees $i+Ej\le n+h$ where $i\ge1$ is from $U$ and $j\ge h$ is from $U^h$. This uses the Frobenius identity at power $E$. The product of coefficients is a sum of products of binary binomial coefficients in $B$, with the lower indices summing to
$$
                       i+j\le n+h-(E-1)j\le n-(E-2)h<n .
$$
Each product is just one binary binomial coefficient with lower index the bitwise OR of those indices. Indeed $(1+\delta)^B$ modulo $\delta^K$ is unchanged by reducing $B$ modulo $K$, and its coefficients are given by the subsets of the set bits of that representative. This also handles negative $B$. Summing over $d$ now gives a coefficient of $D$ of strictly lower degree, as claimed.

Thus the constant coefficient of $D$ in $\delta$ is known to be zero and every next coefficient is determined with diagonal 1. The calculation can be implemented as ordinary binary elimination on $K-1$ columns. Pair the index zero with each $B=1,\ldots,K-1$. For the latter set $a=C-EB$, $t=[B/a]_K$ and use the column
$$
               (1+V^C)\sum_{i=1}^{t} V^{ia}.
$$
The quotient $B/a$ here denotes modular division. To justify these abstract columns, replace $B$ in the numerator of the geometric ratio by $at$ and leave $a$ fixed. They agree modulo $K$, so the change has valuation at least $K$ in the numerator. The extra factor cancels the one lost degree from division. The column at zero vanishes. The proof of triangularity works for arbitrary even-sum lists of indices, so these columns are independent.

The [binary tests](prefix-dyadic.csv) used 69 input and depth pairs at five widths from 4 through 64. All 345 reconstructions matched the direct squarefree lists. There were 8,211 independent columns across the tests. The supplier used 7,036,660 individual gcd calls.

## 2. Actual collisions at the first endpoint

Let $M=qK$. The [collision table](prefix-collisions.csv) supplies twelve pairs with the same $N\bmod 2EM$ and exactly the same ordinary nonunit parity vector below $N/E$ modulo $M$. They have different signed tables (2) of note 289. All primes in each example are positive representatives congruent to 1 modulo $E$.

For example take $E=8$, $q=3$, $K=4$ and
$$
      179129=17\cdot41\cdot257,\qquad
      120377=17\cdot73\cdot97 .
$$
Both products are 185 modulo 192. In each parity vector only the entry at residue 0 modulo 12 is one. Their signed tables differ at eight cells. Changing the numerator to 3 separates them. These examples refute recovery of the whole signed table from that particular array and the indicated modular data alone. They use different integers. They have no implication of indistinguishability from $N$ itself.

For **every one of the twelve pairs** the two distributions become equal after merging $a$ with $-a\bmod q$ at each $B\bmod K$. This is exactly the ambiguity the odd-order labels can ignore. It motivated testing the projected information directly.

## 3. A finite test of the projection on arbitrary input tables

Let $W\mid K$ be a power of two. The target now merges opposite residues modulo $q$ and folds $B$ modulo $W$. It keeps no other information from the input table. The question is whether every linear dependency of the observation is already a dependency of this projection.

Normalize by $C=1$ since multiplication of exponent indices by $C^{-1}$ permutes the cyclic ring modulo $M$, the input cells and the sign classes. Index the cells by $B\bmod M$ with $a=1-EB$ a unit modulo $q$. Pair each nonzero $B$ with zero to obtain a basis of the even-sum space. For the measurement take the geometric column
$$
         \sum_{i=1}^{[B/a]_M} X^{ia},\qquad X^M=1,
$$
modulo the single all-ones word. A full period changes only that word as $a$ is a unit. Equivalently the observation keeps the cyclotomic component and the component at $Y=1$ up to one constant word. The projected column toggles the two cells associated with $B$ and zero. Binary elimination on the measurement columns carries along the projected columns, and the rank of the latter on dependencies measures lost output dimensions. A loss of zero proves recovery at the tested parameters, independently of how the integer is factored. It is a sufficient test even when the discarded all-ones bit might convey extra information.

The [projected rank census](prefix-projection.csv) used all 26 odd primes through 103, $E=2^e$ for $2\le e\le12$, and target width $W=4$. At $K=4$ there were 93 cases with some loss. At width 8 there were 86 losses **when discarding the entire component at 1**. At the same width keeping it up to one all-ones word left only three cases with any loss. Two of those passed at width 16. The last, $q=89$, $E=4096$, passed at width 32. Across all 286 final matrices the signed input kernel dimensions summed to 1,859, yet all their projected losses were zero.

**Open question.** Does some polynomial $K=K(q,W)$ always suffice for that projection at numerator 1, uniformly in the stage? These tests give no bound for larger widths or moduli. The proven alternative is the two-numerator construction of note 289, or the one-endpoint family of [note 291](291-one-endpoint.md) at a specially chosen numerator. Even a positive answer would leave the cost of the prefix parity supplier unresolved.
