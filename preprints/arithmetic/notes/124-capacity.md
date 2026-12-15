# Missing opposite ends of two valuation sums

Research derivation with Astra Ultra • 14 December 2026

An obstruction at a large prime can use the bottom of one column and the top of another. This gives direct negative decisions for certain powers of integers with many possible factor sizes. A factor-count hypothesis is enough. No ratio bound on the factors is needed.

## 1. Local statement

Let $M>1$ be odd, $K\ge1$, $N=M^{2K-1}$, $A=2^i$, $B=2^j$, with legal indices. Suppose $B=cM+\delta$ for even $c$ and positive $\delta$. For a prime power $p^e\parallel M$ with $p>\delta$, a necessary condition for $N\mid C_i C_j$ is
$$
                  (p^e)^K\le \max(A,B/p).                        \tag{1}
$$
Indeed for each $1\le h\le e$, the quotient $\lfloor B/p^h\rfloor=cM/p^h$ is even. If (1) fails, row $i$ can contribute only at the first $eK-1$ levels. Row $j$ cannot contribute above $eK$, and its first $e$ levels give nothing. The sum is at most $eK-1+eK-e=e(2K-1)-1$. This is insufficient by [note 01](01-signatures.md).

For example, if a residual product $R$ of complete prime-power blocks of $M$ has at most $K$ distinct prime factors, and its primes all exceed $\max(\delta,B/R)$, then $R>A$ forces a negative decision. One block has $(p^e)^K\ge R$. This variant works after any known small-factor removal and permits repetitions. It requires the stated promise or a certificate for those bounds.

## 2. A checkable width with one factor-count promise

Let $K\ge2$, $A=2^i$, $B=4A$, $M=2A-w>1$ odd with $w>0$. Assume
$$
             \Omega(M)\le K,\qquad (2w)^K<M,                    \tag{2}
$$
where $\Omega$ counts prime factors with multiplicity. Then
$$
                      M^{2K-1}\nmid C_iC_{i+2}.                  \tag{3}
$$
The largest prime $p$ satisfies $p^K\ge M$ and $p>2w$. Since $M>(2w)^K\ge4w^2$, we have $M>A$ and $B=2M+2w<3M\le pM$. Thus (1) fails at the largest prime. All comparisons except the factor count are public. Given $N,i,j$ one can try all $K$ through the bit length and take exact integer roots when $j=i+2$. The argument does not supply the count for an arbitrary input.

For a semiprime base put $K=2$. Every such base immediately below $2^{i+1}$ with $w<\sqrt M/2$ gives a negative decision at modulus $M^3$, irrespective of the relative sizes of its two factors.

## 3. Development and checks

Astra's first criterion here used $Q=M/B^{(K-1)/K}>\max(2w,B^{1/(K+1)})$ and additionally required odd $K$ or $M\equiv3\bmod4$. A prime exceeding $B^{1/K}$ already prevents enough contributions. Otherwise the product and $\Omega(M)\le K$ force exactly $K$ factors, all at least $Q$. If every prime received a first contribution then each cofactor $M/p$ would be 3 modulo four, since $\lfloor A/p\rfloor=(M/p-1)/2$ and $\lfloor B/p\rfloor=2M/p$. Multiplication would give $M\equiv(-M)^K\bmod4$, impossible in the indicated classes. The simpler argument above uses the largest prime at both ends of the sum and removes the residue and $Q$ conditions.

[The census](capacity-gaps.csv) included 5,130 size-qualified inputs. Of the 2,783 meeting the count promise, 1,130 also met the first criterion, including 28 needing its residue argument. The other 1,653 are additional decisions. Independent base-prime doubling confirmed every negative answer. There were 93 positive cases among the inputs outside the count bound. For example $K=2$, $i=16$, $w=105$ gives $M=130967=19\cdot61\cdot113$. The two valuation totals in prime order are $4,3,3$, so $M^3$ divides the product. This rules out dropping the count restriction based only on the public width.
