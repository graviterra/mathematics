# Why three-prime rows collapse and how to repair some of them

Research derivation with an independent Astra Ultra review • 14 December 2026

This separate experiment concerns reconstruction **given the original predicate**. It explains failures in [note 109](109-almost-all.md). Computing the measurements remains open.

## 1. The common and private bits

Let $N$ be a product of three distinct odd primes and $D_1,D_2,D_3$ their reciprocal words from [note 01](01-signatures.md) at length $b$. Let $C$ be their bitwise AND. It can be read from the diagonal. An isolating column has two ones, so its row of the decision matrix is exactly the missing prime's signature. In its absence every column has zero, one or three ones. Therefore
$$
          D_i=C\mathbin{\rm OR}E_i,\qquad E_i\mathbin{\rm AND}E_j=0
                  \quad(i\ne j),
$$
where $E_i$ contains the ones outside $C$. Every pairwise AND is $C$ and every full row is either $C$ or all ones. Indeed a row is the AND over the primes missed at its index. Under these conditions that set is empty or has at least two members.

An inexpensive repair is to add a few one-bits to $C$ and apply the original decoder, checking each candidate by division. The perturbed word need not be an exact signature to give a proper divisor. A fixed budget of $d$ edits costs $O(b^d)$ trials and no additional predicate calls. The reviewer found one edit sufficient on the ten previously recorded decoder failures and on 16 further failures among 807,086 squarefree odd products with at least three primes between 500,000 and 5,000,000. These last counts are reviewer observations. The matched-width controls below were rerun independently and rule out extrapolating that one-edit pattern.

## 2. Why failure is rare even for factors of equal width

Take $k$ distinct primes of $m$ bits with $m\ge3$. Consider just columns $m+1$ through $2m-2$, a block of $m-2$ bits. Only first powers contribute. With the leading one at column $m$, the block gives $\lfloor X/p\rfloor$ for $X=2^{2m-2}$. At any value $a$ occurring, $a\ge2^{m-2}$. The interval $(X/(a+1),X/a]$ has length below four, hence contains at most two odd integers.

Absence of an isolating column forbids exactly the $k$ weight-$k-1$ patterns in each of these positions. The number of ordered tuples failing isolation is at most
$$
                          2^k(2^k-k)^{m-2}.
$$
The estimate counts allowed binary arrays first and uses the two choices per inverse interval afterwards. No random-digit assumption enters it. Since there are order $2^m/m$ primes of $m$ bits by the [prime number theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_pset9.pdf#page=7), the fraction is
$$
                O_k\!\left(m^k(1-k/2^k)^{m-2}\right)
$$
for fixed $k$. It tends to zero even for $3\le k\le(1-\epsilon)\log_2 m$ with fixed $\epsilon>0$. In that range one may bound the log of the fraction by $O(k\log m)-(m-2)k/2^k$, which tends to minus infinity. A union over all subtuples of size at least three preserves convergence since there are at most $2^k$ subsets and $j/2^j$ decreases for $j\ge3$. Pairs are covered by note 01. This is a matched-size family complementing the log-separated argument of note 109.

## 3. Repair guided by the known product

For triples write $c=C\mathbin{\rm div}2^{b-(2m-2)}$ and $a_i^*=\lfloor X/p_i\rfloor=c+f_i$. The masks $f_i$ are disjoint and use only the zero positions of $c$ in the block. If there are $z$ such positions, at least one mask has at most $\lfloor z/3\rfloor$ ones. Its inverse interval gives a factor after enumerating those sparse completions. More generally for $k$ primes, at most $k-2$ private ones occur per noncommon column and one mask has at most $\lfloor(k-2)z/k\rfloor$ ones, possibly shared.

Here is a stronger branching bound for three primes. Begin with $a_i=c$ and add the still unknown private powers of two in descending order. At a true partial assignment put
$$
                \Delta=(X^3/N-a_1a_2a_3)/c^2 .
$$
If the largest remaining private weight is $H$, the sum of the increments from $a_i$ to $X/p_i$ is greater than $H$ and less than $2H+2$. The disjoint remaining bits contribute at most $2H-1$, and there are three nonintegral fractional tails. Every factor is at least $c$ and below $2c$. Telescoping the product therefore gives $H<\Delta<8H+8\le16H$. Among powers of two at most four satisfy $\Delta/16<H<\Delta$. Branch over these and the three possible owners, enforcing the allowed empty positions. At each node test all three inverse intervals before continuing. When every private bit of one coordinate has been assigned, its true prime is among at most two odd candidates.

This yields $O(12^s\operatorname{poly}(b))$ work for total private bit count at most $s$, using exact rational comparisons. A bound $s=O(\log b)$ suffices for polynomial time even with many unused zeros. There is no proof of such a bound on all inputs. Trying the possible values of $m$ adds only polynomial overhead.

## 4. Two matched-width checks

For each width, filter triples by fixing the first two words. The third must contain their intersection and avoid their symmetric difference. Bitsets of the prime indices satisfying these tests impose all the constraints simultaneously. Keep triples in increasing order at their actual product length. The following counts were independently reproduced.

| Width | All triples | No isolating column | Full decoder misses | Minimum edits on those misses, 1 / 2 / 3 / 4 |
|---|---:|---:|---:|---:|
| [14 bits](triple-failures.csv) | 110,129,240 | 235 | 182 | 102 / 72 / 8 / 0 |
| [15 bits](triple-holdout.csv) | 696,843,420 | 501 | 399 | 199 / 171 / 27 / 2 |

The full-word edit budget omits position 1, always zero. For $N=14870264402303=18211\cdot27773\cdot29401$ the common word is 562057151. No completion of up to three bits gives a proper divisor by the full decoder. Four suffice. Using only the short block, three suffice. This difference arises because a short prefix can identify a prime by division even when lower digits of the common word are missing.

## 5. The same collapse after lifting

Write $v_p(i)=\nu_p(C_i)$, $m_i=\min_{p\mid N} v_p(i)$ and
$$
           M_{ij}=\max\{h:N^h\mid C_i C_j\}
                  =\min_{p\mid N}(v_p(i)+v_p(j)).
$$
The last equality uses squarefreeness. If no column has a unique minimizer, any two minimizing sets meet, since each has at least two of three members. Then $M_{ij}=m_i+m_j$ for every pair. Conversely, if the ordinary full decoder failed, every $D_p$ differs from $C$. A unique minimizer $p$ in a scanned column then has a private bit in some original column $j$, where $p$ is absent from the minimizing set. This gives $M_{ij}>m_i+m_j$. On these failed triples, and on a scan containing the original columns, additivity is exactly the absence of a unique minimum. The row recovery when it fails is described in [note 110](110-lifted-rows.md). This equivalence is specific to the stated hypotheses.
