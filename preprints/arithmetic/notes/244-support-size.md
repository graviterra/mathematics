# A bounded number of contributing discriminants is a decoding problem

Research derivation and exhaustive finite checks • 15 December 2026

The [nine-table threshold](239-pooling.md) suggests a question that can be settled exactly. Given a list of arithmetic columns, is there a separating relation involving at most $t$ entries? **The bounded-support decision problem below is NP-complete. Without the support bound a separating relation can be found in polynomial time.** This distinction holds on constructed lists with a single small modulus, a common exponent, and the same returned modular root for every entry.

The complexity result concerns the search for a short certificate in an explicitly supplied list. Factoring the modulus in the reduction is trivial. This result gives no lower bound on factoring, on obtaining the averages, or on a prescribed small-prime search. The reduction is presented here without a claim of priority.

## Exact decision problem

Fix $N=65$. Supply a common positive power of two $e$ in unary, a list of distinct positive integers $k_j$ in binary, and a bound $t$. Require $k_j\equiv3\bmod65$ and $65k_j\equiv7\bmod8$. For discriminant $-65k_j$ take $I=(2,1)$ and decode the reduced square of $I^e$ by [note 237](237-failed-roots.md). Require that the half has leading coefficient $2^e$, that the square has leading coefficient $a_j>1$ congruent to four modulo 65, and that the returned modular root is exactly two. Reject malformed inputs.

Is there a subset $S$ of at most $t$ indices such that
$$
      A=\prod_{j\in S}a_j\ \text{is a square},\qquad
      1<\gcd(2^{|S|}-\sqrt A,65)<65\ ?
$$
Membership in NP follows from computing the reduced powers and checking the subset, one integer square root and one gcd. Unbounded existence is decidable by the basis method in [note 238](238-restricted-signs.md), with a gcd basis for the valuation parities. We show hardness by preserving the complete family of feasible subsets of a binary syndrome instance.

## Realizing an arbitrary binary matrix and sign row

Let $C$ be an arbitrary $s$ by $m$ binary matrix with $s,m\ge1$ and let $u$ be any binary row of length $m$. Set
$$
 D=65(2s)!,\qquad Q_i=1+(Di)^2,\quad i=1,\ldots,s .
$$
All $Q_i$ are one modulo 65 and lie strictly between consecutive squares. They are pairwise coprime. If a prime divides $Q_i$ and $Q_h$ with $i<h$, it cannot divide $D$, yet must divide $(h-i)(h+i)$ whose prime divisors all divide $(2s)!$. Consequently their rational square classes are independent. No factorization of them is needed.

For $j=0,\ldots,m-1$ define
$$
 T_j=1+130(j+1)+50u_j,\qquad
 a_j=4T_j^2\prod_{i:C_{ij}=1}Q_i .
$$
The residue $T_j$ is $51^{u_j}$ modulo 65, with $51^2=1\bmod65$. Thus every $a_j$ is four modulo 65 and has the same supplied root two. The $a_j$ are distinct. Equality first forces equal columns by independence of the $Q_i$, then equal $T_j$, then equal indices. A common exponent in [note 243](243-norm-two.md) with $k_0=3$ produces valid distinct multipliers realizing this list. The bit lengths are polynomial in the size of the binary matrix, since $\log D=O(s\log(s+1))$ and even a full column uses only $s$ factors. The common unary exponent also has polynomial length.

For a subset vector $v$, the selected product is a square precisely when $Cv=0$. In that case its positive square root is congruent to $2^{|v|}51^{uv}$, since the even multiplicities of the $Q_i$ contribute one. The gcd is 65 for $uv=0$ and five for $uv=1$. Therefore **every** system
$$
          Cv=0,\qquad uv=1
$$
appears exactly as the productive subsets of such an arithmetic list. For example, take $C$ to be the vertex-edge incidence of an arbitrary cycle and $u$ nonzero at only one edge. Its full set of edges is the unique productive subset. The minimum can be arbitrarily large even with the root fixed at two.

## Reduction and limits

The binary syndrome decision problem asks whether $Hv=w$ has a solution of Hamming weight at most $t$. Its NP-completeness is due to [Berlekamp, McEliece and van Tilborg, 1978](https://authors.library.caltech.edu/records/aw9vs-ann16). See also the [syndrome formulation](https://mathworld.wolfram.com/SyndromeDecodingProblem.html). We can assume $w\ne0$ since the zero case is always yes for a nonnegative bound and may be sent to a fixed yes instance. For any position $h$ where $w_h=1$, let $u$ be the corresponding row of $H$ and set
$$
                 C=H+w u
$$
over the binary field. If $Hv=w$ then $uv=1$ and $Cv=0$. Conversely these two conditions imply $Hv=w$. All subset sizes are preserved. This proves the claim.

The construction permits composite auxiliary integers of polynomial **bit length in the explicit matrix**, not a prescribed list of small primes polynomial in the bit length of 65. A universal algorithm on $N$ alone is free to generate much more structured lists and needs only one productive relation, of any length that fits its computational budget. The result therefore argues for retaining full linear information when combining failed tests. It does not establish that this particular family of auxiliary integers should be searched.

## Checks

[All small instances and deterministic samples](norm-two-syndromes.csv) cover 4,664 syndrome instances, of which 3,032 have some solution. For each, we encoded the multipliers, decoded them again from class powers, and tested all subset vectors. All 112,384 membership comparisons agreed. There were 7,244 productive subsets. These are finite arithmetic checks on the reduction. The proof of the complexity statement is the size-preserving construction.
