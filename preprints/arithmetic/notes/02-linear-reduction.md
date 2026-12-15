# Linear-query reduction for products of two distinct odd primes

Research derivation, 14 December 2026. The proof below is mathematical. Computations are separate checks. Priority in the literature has not been established.

## Statement

Let $N=pq$ with unknown distinct odd primes $p<q$. Put $b=\operatorname{bitlength}(N)$ and $M=2^b$. Given a decision procedure for $Q(i,j)=[N\mid C_i C_j]$ one can recover a prime factor in **at most $9b$ decisions**, in at most two parallel batches and with polynomial extra bit work. Every decision uses the same $N$. All indices can be kept distinct within each query. This improves the direct quadratic query count in [the signature note](01-signatures.md).

This is a reduction from factoring. It does not implement $Q$.

## What the first batch measures

Write $U=D_p$ and $V=D_q$ as in the signature note. Label their bit positions from the most significant end, starting at 1. Let $A=U\mathbin{\&}V$ be their bitwise AND. Since $C_1=2$ and $N$ is odd, querying $Q(1,j)$ for $j>1$ reads the entire common word $A$, with the first bit zero.

A position is *exclusive* if exactly one of the two words has a 1 there. The row $Q(i,\cdot)$ of an exclusive position $i$ is exactly the other word. The self-entry is zero. Every candidate factor returned by a decoder on a trial word must be tested by proper divisibility. A zero word can simply be skipped.

Query also every distinct pair with $i+j=b$ or $i+j=b+1$. There are at most $b$ such pairs. If any such answer is yes while both common bits are zero, both endpoints are exclusive. One row is enough to finish. An immediate optional shortcut is to try decoding $A$ itself.

## Unequal prime bit lengths

Let $f$ and $g$ be the bit lengths of $p$ and $q$. These are the first set positions of their respective words, since $2^{f-1}<p<2^f$ and similarly for $q$. The bit length of the product shows $f+g\in\{b,b+1\}$.

When $f<g$, position $f$ is exclusive, and $Q(f,g)=1$. If $g$ is exclusive, the first batch finds a pair with two noncommon endpoints. Otherwise $g$ is the **first common position**. If that position is $h$, try the rows $b-h$ and $b+1-h$ that lie in $[2,h)$. At least one equals $f$ in this remaining case. This costs at most two rows.

### A counterexample that changed the procedure

For $N=55$, the words of 5 and 11 are $001110$ and $000101$. Position 4 is common. The answer to $Q(2,4)$ is yes even though position 2 occurs in neither word. Inferring exclusivity of position 2 from this answer would be wrong. The corrected first batch requires both endpoints to be noncommon. The first-common-position rule handles the remaining situation.

## Equal prime bit lengths

This part bounds the location of the leading disagreement using only $N$ and $A$. Put

$$
 Z=\left\lfloor M/\sqrt N\right\rfloor,\quad d=Z-A,\quad
 W=U\mathbin{\mathrm{xor}} V,\quad H=2^{\lfloor\log_2 W\rfloor}.
$$

Compute $Z$ exactly as the integer square root of $\lfloor M^2/N\rfloor$. The signature decoder guarantees $U>V$, so $W>0$.

**Location lemma.** When $f=g$,

$$
 \boxed{d-2 < H < 3(d+4).}
$$

**Proof.** Equal bit lengths give $q/p<2$. Set $u=M/p$ and $v=M/q$. Then $1<u/v<2$, $v>p\ge5$, $M/p^2<4$ and $M/q^2<2$. All reciprocal powers beyond the first can add at most the bottom two bits to $U$ and the bottom bit to $V$. Hence

$$
 u-1<U\le u+3,\qquad v-1<V\le v+1,\qquad U/V<4.
$$

For the lower estimate, $\sqrt{UV}>(1-1/v)\sqrt{uv}>\sqrt{uv}-2$. For the upper estimate apply the arithmetic-geometric mean inequality to $(u+3)\sqrt{v/u}$ and $(v+1)\sqrt{u/v}$. This gives

$$
 \sqrt{UV}\le\sqrt{uv}+\tfrac32\sqrt{v/u}+\tfrac12\sqrt{u/v}
 < Z+4 .
$$

Since $\sqrt{uv}=M/\sqrt N$, it follows that $d-2<\sqrt{UV}-A<d+4$. Also

$$
 \sqrt{UV}-A=\frac{U-V}{\sqrt{U/V}+1}+V-A,\qquad
 W=U-V+2(V-A).
$$

As $1<U/V<4$ and $V\ge A$, we have $W/3\le\sqrt{UV}-A\le W/2$. The result follows from $H\le W<2H$. $\square$

If $d\le3$, candidate powers of two are positive and below 21, so there are at most five. If $d\ge4$, the ratio of the two bounds is at most 15, again leaving at most five. For each candidate $H=2^k$, try row $b-k$ if its common bit is zero. The true leading disagreement yields a full prime signature.

## Query schedule

1. In one batch read $A$ and the two sets of pairs with index sum $b$ or $b+1$.
2. If a certified two-exclusive-endpoint pair was found, request one row. Otherwise request at most two rows from the first common position and at most five rows from the location lemma. Ignore positions already known to be common. All self-entries are known.
3. Decode each candidate word and accept only a verified proper divisor.

The bit-length cases are used in the proof. The algorithm need not know which case applies. The upper bound is $2b+7b$. The normalized values $M/p$ and $M/q$ occur only in the proof.

## Worked example

For $N=5963=67\cdot89$, $b=13$. The two words have values 123 and 93. Their AND is 89, $Z=106$, and $d=17$. The highest differing weight is 32, between 15 and 63. The candidate weights are 16 and 32. The latter supplies the missing distinguishing row.

## Verification

Direct binomial arithmetic was used for all 18,181 distinct odd semiprimes through 100,000. A larger, separate check through one million used the proven floor-division identities to simulate the answers with the known factors. For the latter, 168,330 inputs were checked. The test asked one row at a time and stopped early. It never exceeded the proved bound. See [the evidence table](evidence.csv).
