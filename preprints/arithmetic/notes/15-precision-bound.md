# Why the short calculation does not finish the factoring reduction

The preceding notes give an exact cancellation law, an individual parity algorithm and an unrestricted factoring reduction to parity. Their ranges can now be compared directly. This note rules out two specific ways of combining them. It gives no impossibility result for classical factoring in general.

## 1. Size bound for every choice of masks

Put $M=2^k$ and let $A=\max X$, $B=(\max Y)^r$ for the odd subcubes in [note 13](13-cancellation.md). Use $w$ from its table and $D=\max(0,M/4-w)$.

**Lemma.** For every pair of masks and every power of two $r$,
$$
                         4w\le 2(A+B).
$$

For $r=1$, the table gives $w\le a+b+eL+fK$ since the equal case adds $L+K$ and the unequal case adds less. For one side $4(a+eL)\le2\max X$ because $L\le a+1$ and $\max X\ge4a+2e+1$. Apply the same fact on the other side. For $r>1$ the table gives $4w\le A+2r\max Y$. If $\max Y>1$ then $r\max Y\le(\max Y)^r$ since $2^{r-1}\ge r$. If $\max Y=1$ its mask term is zero. This proves the lemma.

**Precision bound.** Suppose all candidate products are below $CM$ for a positive number $C$. If $D\le M/8$, then
$$
                  \min(A,B)<8C .
$$

Indeed $w\ge M/8$, so $A+B\ge M/4$ and one side is at least $M/8$. The maximum product is exactly $AB$ by independence of the two boxes. Dividing $AB<CM$ by the larger side proves the claim.

In particular the rectangles in [note 12](12-parity-reduction.md) have $AB<2N<2M$. If $D\le M/8$, one side has maximum below 16. The exact equality on that rectangle can already be checked by trying at most eight odd integers on the short side, followed by division and an exact root if necessary. Thus an exact rectangle requiring two large factors cannot gain polynomial time merely by retuning the masks until $D$ is small.

More generally the same limitation holds with any polynomial bound on the number of possible multiples of $M$ in the full numerical span $[0,AB]$. It does not exclude an approach that cancels many such multiples at once using additional structure. The bound concerns the span, not the number of actually attained products in a sparse box.

## 2. Which calls are unavoidable for the current reduction

Let $N$ be an odd composite that is not a perfect power and whose least prime divisor exceeds 15. In a successful query of note 12, $y>1$ implies $y\ge17$. If $r=1$, the smaller-side restriction gives $x>1$. If $r>1$ then $x=1$ would make $N$ a perfect power. Consequently $x\ge17$ as well. Every successful rectangle must have
$$
                          D>2^{k-3}.
$$

This holds for every choice of order of the queries in that reduction. For example $N=17\cdot19=323$ has $k=9$. The search cannot recover a divisor via any rectangle with $D\le64$. Even perfect knowledge of every short-series answer on such rectangles would leave the successful rectangle unresolved.

## 3. A restriction on combining periodic answers

Suppose at a fixed $k\ge4$ the only data about an odd target $n$ are answers for masks chosen independently of $n$, with $D\le M/16$ for every query. Each answer depends only on $n\bmod M/4$ by the period theorem. Any Boolean combination has the same property. This remains true if later choices depend solely on earlier answers.

For a concrete separation take $k=2h$, $h\ge3$, and use the same interval of odd numbers below $2^h$ on both sides with $r=1$. All products are below $M$. Swapping the factors cancels every off-diagonal pair. Thus the coefficient is exactly the indicator of an odd square in this interval. Put
$$
           n_0=(2^h-1)^2,\qquad n_1=n_0-M/4 .
$$
Both are odd $k$-bit numbers with the same residue modulo $M/4$. The first has parity 1. The second is not a square. Otherwise for $z>0$ the two factors of
$$
              (2^h-1-z)(2^h-1+z)=2^{2h-2}
$$
would both be powers of two. The larger must be $2^h$, forcing $z=1$ and the smaller factor $2^h-2$, which is not a power of two for $h\ge3$.

This rules out a target-independent formula using only these short-period answers. A procedure that reads all bits of $n$ to choose new targets, masks or other calculations is outside the argument. Indeed the example itself is easy by integer square root.

## 4. Implication for the search

The cost of [note 14](14-short-series.md) is polynomial in $k$ and $D$. In its present form it constructs both series through $D$ places. On the hard positive rectangles this means visiting exponentially many places. A direct improvement must skip intermediate terms, use a different algebra that enforces equality, or cancel the contributions of many other integer products while retaining the desired one. Neither the period calculation nor the existence of a short formula for $w$ supplies that operation.
