# Two carries suffice without factoring the smaller product

Research derivation • 14 December 2026

A small product of signed residues lets us find factors from $N$ alone. The initial algorithm recursively factored possible smaller products. **One gcd calculation removes the entire recursion.** We give the stronger version first, characterize every split it can make on two primes, and bound even the union over every binary cutoff. This is a polynomial-time decision algorithm for a restricted family of inputs.

## 1. The direct algorithm

Let $N=pq$ be a product of distinct odd primes, $b$ its bit length, $U=2^t$ with $t\ge1$, and $K,J$ positive integers. Use $[x]_m$ for the least nonnegative residue. For each $k=-K,\ldots,K-1$ and $j=-J,\ldots,J-1$, form
$$
 w=[N]_U+kU,\qquad H=[N+w]_{U^2}+jU^2,\qquad D=H^2-4Nw.
$$
If $D$ is a nonnegative square, try $\gcd(N,H+\sqrt D)$ and $\gcd(N,H-\sqrt D)$. Return any proper factor. Otherwise continue. An exhausted search is inconclusive. The cost is $4KJ$ trials per cutoff or less, each polynomial in the bit lengths. A split gives every answer to the [binomial decision](01-signatures.md) on this promise. A split of a general composite can require more work on its children.

**Exact criterion.** A trial gives a proper factor if and only if there are signed integers $r,s$ with
$$
 \begin{gathered}
 r\equiv p,\quad s\equiv q\pmod U,\qquad
 w=rs,\qquad H=qr+ps,\\
                  p\nmid r\quad\text{or}\quad q\nmid s .
 \end{gathered}                                                   \tag{1}
$$
In particular the whole search succeeds exactly when such representatives satisfy
$$
               |rs|<KU,\qquad -JU^2\le qr+ps<JU^2 .              \tag{2}
$$
Here **all** representatives are allowed, including ones outside the centered range.

For sufficiency, $(p-r)(q-s)$ is a multiple of $U^2$. Thus the two congruences on $w,H$ hold. The roots of $Z^2-HZ+Nw$ are $qr$ and $ps$. The discriminant is $(qr-ps)^2$. Since $N$ is odd, doubling either root leaves its gcd with $N$ unchanged. The last condition of (1) ensures at least one proper gcd. The strict bound for $w$ is exact since $w$ is odd.

Conversely, a square discriminant gives integer roots because its square root has the parity of $H$. A proper gcd identifies a root divisible by only one prime. The other root must contain the other prime since their product is $Nw$. Thus name them $qr$ and $ps$, which gives $rs=w$. Both representatives are odd. Write $A=p-r,B=q-s$. The search congruences imply
$$
        U^2\mid AB,\qquad U\mid rB+sA
$$
by expanding $N-w$. If either $A$ or $B$ has valuation less than $t$, the second divisibility forces the two valuations to agree below $t$, contradicting the first. This proves (1), including the cases when a difference is zero. The same argument works prime by prime for any $U$ coprime to $N$ because $rs\equiv N\bmod U$ makes both representatives units there. For odd $U$ include the endpoint $w=-KU$ only if it can occur, which coprimality excludes for $U>1$.

## 2. A simple guarantee of 96 trials

Take $t=\lceil b/3\rceil$, $K=4,J=6$. For $p<q<2p$, use the centered residues $r,s$ in $(-U/2,U/2)$, with $b\ge 11$. It suffices that
$$
                         |r|,|s|\le2\sqrt U .
$$
Indeed $|rs|\le4U$ with equality impossible by parity. Also
$$
             |qr+ps|<4\sqrt{2N U}<6U^2
$$
since $N<U^3$. At least $q>U/2$ because $q>\sqrt N$ and $N\ge2^{b-1}$. Thus $0<|s|<q$. No primality, smoothness or factorization of $r$ or $s$ enters. Small inputs can be handled directly. More generally (2) allows unbalanced factors and cancellations, and any polynomially bounded $K,J$ still give a polynomial-time search even across $t=1,\ldots,b$.

**Relation to known methods.** Put $m=(N+w-H)/U^2$ and $L=(N-w)/U+mU$. Then
$$
                         D/U^2=L^2-4mN.
$$
For genuine residues with $p=Ua+r,q=Uc+s$, one has $m=ac$ and $L=aq+cp$. Hence for positive $m$ the square test is also a multiplier version of Fermat's method. See [Lehman, Factoring Large Integers](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1974_v028_n126/2005940.pdf) and [Hittmeir, Theorem 2.1](https://arxiv.org/abs/2006.16729). The specific contribution here is the parameterization by the two carries, its exact converse and the coverage estimate below. No priority claim is made.

## 3. Why the original recursion can be discarded

For comparison, at bit length above a fixed $B\ge10$ the initial method required balance and the same small centered residues as section 2, with $|r|,|s|$ prime and their product recursively satisfying these conditions until the cutoff. Equal factors in a child are allowed. The base case factors by odd trial division. For each $k$ recursively try to split $|w|$, returning at most one verified pair. In the guaranteed case this pair is unique up to exchange. Try the smaller absolute factor as $|r|$, with both signs for $r$ and $s=w/r$. Try all $j$. Check each candidate $p=(H\pm\sqrt D)/(2s)$ by integral division, the product, the two residues and the weighted sum. Verify that both factors exceed one. Outside the promise a returned pair remains reliable, but a missing or differently split child can stop a path.

The child has at most $t+2$ bits, so even the eight-way tree has polynomial size. There is stronger sharing. At any cutoff $t$ every positive child is less than $4\cdot2^t$ and congruent to the original input or its negative modulo $2^t$. This follows down the tree because cutoffs decrease and absolute value only changes a sign. At most eight values per cutoff are possible. Memoization therefore uses at most $1+8b$ distinct states. This explains why the recursive experiment was small. Once $D$ was recognized as the square of a difference of **multiples** of the hidden factors, no decomposition of $w$ was needed at all.

An early prototype tried only one sign when $w>0$. Both negative residues are possible. The recursive results here use both signs. The direct test handles either case automatically.

## 4. Evidence

[The recursive census](suffix-census.csv) and [the direct comparison](suffix-direct.csv) use identical samples. The direct method used only $N$ with section 2's parameters.

| Inputs | Recursive splits | Direct splits | Direct only | Direct misses |
|---|---:|---:|---:|---:|
| 17,984 distinct odd semiprimes with 11 or more bits through 100,000 | 1,339 | 4,331 | 2,992 | 13,653 |
| 32,768 sampled equal-width pairs | 405 | 3,128 | 2,723 | 29,640 |
| Total | 1,744 | 7,459 | 5,715 | 43,293 |

The recursive promise held 569 times. The direct test succeeded on all 7,449 cases meeting the centered version of (1)–(2), plus 10 others. No recursive hit was lost. Of the 7,459 direct hits, 6,194 were missed by the specific $K=0$ experiment of [note 94](94-odd-gap.md). In the largest random slice only 128 of 8,192 inputs split.

[The independent representative check](suffix-exact.csv) enumerated all possible signed representatives in the product bound and compared entire successful trial sets at all 8,802 cutoffs for 798 small inputs. All 12,176 successful trials agreed. This is a test of the converse too.

[Five constructed chains](suffix-chains.csv) have top lengths 246, 300, 354, 408 and 462 bits. The last has successive lengths 462, 155, 54 and 20. Recursive search there used 31 states, 113 cache hits, 342 discriminant checks and 890 base divisibility checks. [The direct calculation](suffix-large.csv) split the 462-bit input on trial 64 and all 15 nonbase inputs separately. [Prime certificates](suffix-primes.csv) cover all reference factors. The examples were engineered to fall within the promise.

[The end-to-end comparison](suffix-decisions.csv) ran the direct method on the census and the 15 nonbase chain entries, and tested every ordered index pair on its 7,474 successful input records. The reciprocal words of note 01 gave 1,249,613 positive and 2,618,595 negative decisions. Independently counting base-prime carries when doubling $2^{i-1}$ agreed on all 3,868,208 decisions. No central binomial was expanded. These totals exclude the 43,293 inconclusive searches.

## 5. A coverage bound even if every binary cutoff is available

Let $X$ grow through powers of two and let both primes lie in $[X,2X)$. Take $1\le K<X/2$, $J\ge1$. The number of pairs that this search can split, even allowing **any** binary cutoff chosen after seeing $N$, is
$$
 O\left(\log^2(2X)\left(KX+(KJ)^{2/3}X^{4/3}\right)\right).       \tag{3}
$$
This counts actual splits, including those from unexpected representatives. It bounds this rectangular search, with no implication for general factoring algorithms.

First $U\ge4X$ is impossible. Each representative then has magnitude at least $X$ and at least one must differ from the original prime, so has magnitude at least $U/2$. This contradicts $|rs|<KU$. Fix any smaller $U$. There are $O(KU\log(2KU))$ nonzero signed pairs in the product bound by summing $KU/|r|$. Each pair allows at most $(1+X/U)^2$ possible prime pairs even counting integers, so the count at this cutoff is
$$
                       O(KX^2\log(2X)/U).
$$

For the second estimate exchange the two coordinates as needed to impose $|r|\ge|s|$. For each allowed $p$ in its residue class, the interval for $q$ from (2) has length $2JU^2/|r|$, hence at most $1+2JU/|r|$ choices in its residue class. Moreover
$$
  \sum_{|r|\ge|s|\ge1,\ |rs|<KU}\frac1{|r|}
      \le 4\sum_{i=1}^{KU}\frac{\min(i,KU/i)}i=O(\sqrt{KU})
$$
by splitting at $\sqrt{KU}$. The second bound is consequently
$$
                    O(KX\log(2X)+JX\sqrt{KU}).
$$
The minimum of the first estimate and the second is at most the additive first term of the second plus the geometric combination of the two varying terms with exponents $1/3,2/3$. The power of $U$ cancels. Summing over $O(\log X)$ cutoffs proves (3).

By the elementary prime-bucket argument of [note 95, section 5](95-gap-progressions.md), infinitely many such $X$ contain $\gg X/\log^2 X$ primes in the stated interval. Covering all their pairs would force $KJ\ge X/(\log X)^{O(1)}$ along those scales, also true if $K\ge X/2$. Conversely the size order $KJ=O(X)$ suffices for containment by taking $U=2,r=s=1,K=1,J=X$ and using $p+q<4X$. Thus merely increasing both carry ranges by polynomial factors in the bit length cannot make this direct search universal. The bound leaves open a way to **select** sparse, displaced trials without scanning the rectangle.
