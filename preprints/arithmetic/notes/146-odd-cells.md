# Exact interval decisions and the information in a short prefix

Research derivation • 14 December 2026

The [finite exceptions in note 144](144-product-conditioning.md) led to a stronger result. There is an exact algorithm for the **full continuous model** using a constant number of operations on $O(w)$-bit integers per query, including division, highest-set-bit location and square root. It uses both reciprocal digits even when they change exponentially often. A second result identifies how little of the product an algorithm typically needs to give every answer obtainable from a small selection of arbitrary digits.

## 1. The observation that triggered the calculation

At width 13, all 1,404 products where a two-bit certificate improved on the initial interval rule had $b=25$, bits 23 and 21 both zero and query $(14,17)$. With $X=2^{13}$ they have $t=N/X^2<11/32$. Both normalized factors are below $2t<11/16$. For either reciprocal $z=X/p$ this implies $16/11<z<2$.

* For $3/2\le z<2$, $\lfloor2z\rfloor=3$.
* For $16/11<z<3/2$, $\lfloor16z\rfloor=23$.

Thus all 1,404 answers are yes. The previous cutoff retained frequency 2 but dropped 16 because $16>13$. The two digits together have a simple exact test even at arbitrarily large frequencies.

## 2. The continuous model

As in [note 143](143-width-square.md), assume distinct odd primes of common width $w\ge3$, write $X=2^w$ and $t=N/X^2$. For $1\le i\le j\le b$ allow real reciprocal coordinates
$$
        1<z,z'<2,\qquad zz'=1/t.
$$
The local coverage test at index $k$ uses the two parities
$$
               \lfloor2^{k-w}z\rfloor,\qquad
               \lfloor2^{k-2w}z^2\rfloor .
$$
Coverage requires an odd value at either index and either level. A split gives yes if both coordinates are covered. Exclude the finite set of points where an argument at either coordinate is an integer. Such a point cannot be the true split. We can return the common answer if every remaining split agrees. Otherwise the result is mixed. Every definite answer holds for the original integer problem.

If $j<w$, return no. If either index is $w$, return yes. Otherwise $j>w$. Put
$$
             G=2^{j-w},\qquad H=G^2/t=2^{2j}/N.
$$
The two questions are whether a missed coordinate exists, and whether two covered coordinates can occur together.

## 3. Testing for a missed coordinate with one binary mask

The feasible interval for $z$ is $(\max(1,1/(2t)),\min(2,1/t))$. Remove the part already covered by squares by intersecting with the appropriate open interval below.

| Indices | Interval left by the square tests |
|---|---|
| $j\le2w-2$ | $(1,2)$ |
| $j=2w-1$ | $(1,\sqrt2)$ |
| $j=2w,\ i=2w-1$ | Empty |
| $j=2w,\ i\ne2w-1$ | $(\sqrt2,\sqrt3)$ |

An empty intersection gives yes. Otherwise denote its endpoints by $a<d$. The integers $m=\lfloor Gz\rfloor$ attained in the open interval range from $l=\lfloor Ga\rfloor$ to $h=\lceil Gd\rceil-1$. Each occurs on an open set. The lower frequency reads a bit of the **same** integer, since $\lfloor Gz/2^{j-i}\rfloor=m\mathbin{\rm div}2^{j-i}$. Thus a miss exists precisely when some integer in $[l,h]$ has all the bits of the following mask clear,
$$
          B=1\mathbin{\rm OR}
             \begin{cases}2^{j-i}&i\ge w,\\0&i<w.\end{cases}
$$

If $h\mathbin{\rm AND}B=0$ take $h$ itself. Otherwise let $k$ be the highest offending bit of $h$. Keep its higher bits, clear bit $k$ and fill every lower unmasked bit by one. This is the greatest admissible integer at most $h$, since keeping any longer prefix of $h$ violates the mask. Compare the result to $l$. If it is below $l$, the answer is yes. Square roots and endpoint comparisons are exact integer calculations, using squared bounds where necessary.

## 4. The product set of the odd cells

To decide if a yes **exists**, first use only the larger index's first bit. Write $x=Gz,y=Gz'$. Both must lie in $(G,2G)$ and $xy=H$. The permitted odd cells are $(G+1,G+2),(G+3,G+4),\ldots,(2G-1,2G)$. Their pairwise products fill exactly
$$
 \boxed{\quad ((G+1)^2,(2G-1)^2-1)\ \cup\
               ((2G-1)^2,4G^2).\quad}                            \tag{1}
$$
Read an inverted or empty interval as empty.

For $G=2$ this is the single cell squared. Otherwise, at each even $m$ from $G+2$ to $2G-2$ compare consecutive cells $A=(m-1,m)$ and $B'=(m+1,m+2)$. The product $A B'$ starts at $m^2-1$, strictly before $A^2$ ends, and ends at $(m+1)^2-1$. Whenever a further cell $C=(m+3,m+4)$ exists, $AC$ starts at $(m+1)^2-4$ and ends at $m(m+4)>(m+1)^2$. It bridges the gap to $(B')^2$. At the final step no such cell exists. A product outside the last cell squared has at least one coordinate below $2G-2$, so lies below $(2G-2)2G=(2G-1)^2-1$. No product reaches down to $(G+1)^2$. This proves (1).

An open overlap giving the required product yields a nonempty open arc on $xy=H$. Deleting the other index's jump points cannot remove the entire arc.

## 5. Exactly when no split can give yes

The following are the only two negative cases after the trivial indices in section 2.
$$
\begin{aligned}
 &j<2w\quad\text{and}\quad H\le(G+1)^2 ,\\
 &j<2w-1,\quad(i<w\ \text{or}\ i=j),\quad
                 (2G-1)^2-1\le H\le(2G-1)^2 .                 \tag{2}
\end{aligned}
$$

For the bottom range $H\le(G+1)^2$, some coordinate is at most $G+1$ in the scaled variable $x$. Below that boundary the first bit at $j$ is zero and every lower first bit except the excluded index $w$ is also zero. For $j=2w-1$, $G\ge4$ so $1+1/G<\sqrt2$ and that square bit cannot help. For $j=2w$, $G\ge8$ and both $z,z'$ are below $(1+1/G)^2<\sqrt2$, so squares cover both.

For the remaining gap in (1), both $x,y$ are above $2G-2$. If $w<i<j$, that lower first bit is one throughout, since $2^{i-w}\le G/2$ and $z>2-2/G$. For $j=2w-1$ both $z,z'$ exceed or are bounded below by $3/2>\sqrt2$ and the squares cover both. For $j=2w$ this gap is impossible since $H<2G^2$. In the cases still left there is no other useful bit and (1) excludes a yes. At $G=2$ the bottom and gap conditions can overlap, with the same conclusion.

Use (2) for no, the mask for yes, and otherwise return mixed. This classifies the continuous model exactly. It makes no assertion that an integer factor pair exists near a given real split. In particular a mixed classification is an abstention for the original predicate.

## 6. How much of the information can be read at the beginning?

**Theorem.** Put $K=\lfloor c\sqrt w/\log w\rfloor$ for a sufficiently small fixed $c>0$. For a uniform product of distinct $w$-bit primes, except with probability $O(\exp(-c_1\sqrt w))$ for some $c_1>0$, every mixed query has witnesses of both answers among products matching **any** specified set of at most $K$ of its bits and the same length. This holds simultaneously for every query and matching bit pattern.

Here the [transport estimate](145-prime-transport.md) gives a shorter proof than was needed for the initial cutoff. Choose the three exponential scales of [note 144, section 2](144-product-conditioning.md), taking one with neither frequency in $[E,E^{100000})$. For each scale exclude products within $E^{-4}$ in normalized value of any product of two endpoints of the width, square or first-bit intervals at frequencies below $E$. There are $O(E^2)$ such products and the interval estimate of note 145 at modulus one gives exceptional probability $O(E^{-2})$. As in section 3 of note 144, every remaining open cell on the curve in coordinate $u=1/z$ has length $\gg E^{-4}$, using the denominator and irrational-square-root separation bounds.

Partition the original square into $O(E^{12})$ rectangles of sides at most $E^{-6}$. For all patterns of at most $K$ bits together, the chance of occupying any matching rectangle and pattern of weighted mass below $E^{-20}$ is $O(E^{-7})$, since the pattern count is at most $E$. Outside these exceptions, for each real witness choose the midpoint of its cell below frequency $E$. The corresponding rescaling of the source rectangle stays within that cell's axis intervals because its sides are at most $2E^{-6}$ and the curve has slope bounded above and away from zero in magnitude. Prescribe all bits at frequencies at least $E^{100000}$ as in the witness. By (1) of note 144, the target has mass at least $2^{-4}E^{-20}-O(E^{-79})>0$. This gives actual prime witnesses, possibly different for each choice of pattern and desired answer. Taking the three scales together proves the claim.

**Consequence for prefixes.** With length given, read the next $k$ leading digits, where $k\le K$. They restrict $t$ to an interval of length at most $2^{-k}$. At fixed length the feasible reciprocal intervals are nested as $t$ varies. The local coverage set is fixed. Hence the region of guaranteed yes is a single interval for each query, possibly empty. Formula (2) gives at most two intervals for no since $H=G^2/t$ is monotone. The remaining classification is mixed. To certify a whole prefix interval, test the widest feasible reciprocal interval for yes, or containment in a negative interval for no. One can conservatively abstain at equality or test open endpoints by the exact floor and ceiling formulas.

Across all pairs there are only $O(w^2)$ boundaries. Again by the interval estimate the probability of being within $2^{-k}$ of any of them is $O(w^2 2^{-k}+\exp(-c_2\sqrt w))$ with $c_2>0$. Outside this event and the preceding theorem's exceptions, the prefix procedure gives every answer that any $K$ selected bits can certify. In particular:

* With $k=K$, the leading block and the best choice of $K$ arbitrary positions certify the same set of answers with probability tending to one.
* Even $k=\lceil4\log_2 w\rceil$ leading digits suffice with probability tending to one, for large enough $w$ that $k\le K$.

This concerns **zero-error certification with abstention**, including adaptive observations. It does not assert statistical independence of the remaining bits, equality of guessing probabilities, or a lower bound on algorithms that read the whole input. The matching witnesses have the same observed digits, generally different products. A universal solver for the original question still has to exploit information that this model leaves out.

## 7. Independent checks

* The [endpoint calculation](odd-endpoints.csv) enumerated the actual interval products at widths 3 through 9 for 203 index configurations, combining equivalent indices below $w$. It formed 1,776,555 good interval pairs before merging. Across 24,390 internal boundaries and 24,593 intermediate points, the formula agreed with direct unions in all 48,983 comparisons. The comparison included exact products on cell boundaries.
* The [integer comparison](odd-bits.csv) used all 153,159 distinct equal-width prime pairs of widths 3 through 13. Every definite decision was checked against carries. At width 13 the 1,404 additional two-bit cases from [the first pass](width-bits.csv) disappeared. At width 12 the number of inputs with extra decisions fell from 1,607 to 1,149. No monotonicity across widths is assumed.
* An [independent comparison of prefixes](odd-prefix.csv) used the actual sets of primes, with no continuous relaxation. At width 13 exactly two leading digits after the known leading one missed some answer certifiable by two arbitrary digits on 27,159 inputs. A longer prefix of eight digits missed none. This is a finite illustration, separate from the growing-$K$ estimate above.
* On the [eleven still hidden benchmark products](odd-public.csv) the exact test gave the same counts as [note 143](width-public.csv). No new split or independent unblinding occurred. The advance here is the exact classification and the comparison of information available to different tests.
