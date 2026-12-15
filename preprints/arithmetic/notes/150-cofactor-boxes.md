# A sparse set of possible cofactors is enough

Research derivation • 14 December 2026

[Note 148](148-two-coordinates.md) needs a polynomial representing a multiple of a large proper divisor at a small integer point. This note constructs a list of such polynomials directly from the input of the original coefficient question. The guarantee depends on how many integers survive two parity tests. That number can be exponential in the input length.

## 1. The statement and the set being measured

Let $N$ be a product of two distinct odd primes of common bit length $w\ge3$, $b=\operatorname{bitlength}(N)$, $X=2^w$. Put $A=2^i$, $B=2^j$, $1\le i\le j\le b$. A missed prime is one dividing neither coefficient. If $p$ is missed let $y=N/p$ be its cofactor. Allow either orientation of the pair. The widths require
$$
              \max(X/2,N/X)<y<\min(X,2N/X).
$$
For the square tests intersect this interval with the condition on $z=Xy/N$ in [note 146, section 3](146-odd-cells.md). These are just interval cuts, possibly leaving the empty set. For clarity, use $1<z<2$ through $j=2w-2$, $1<z<\sqrt2$ at $j=2w-1$, and $\sqrt2<z<\sqrt3$ at $j=2w$ unless $i=2w-1$, when nothing remains. Write $[L,U]$ for the integer interval left after the cuts. An endpoint corresponding to an exact phase jump cannot be the true factor because odd primes do not divide a power of two.

For each odd $y\in[L,U]$, take least nonnegative residues and retain $y$ when
$$
           0< Ay\bmod 2N<N,\qquad 0< By\bmod 2N<N.             \tag{1}
$$
Write $M$ for the number retained. **There is no divisibility test in this definition of $M$.** The true answer is no exactly when a retained $y$ divides $N$. Indeed $\lfloor Ay/N\rfloor=\lfloor A/p\rfloor$ at such a divisor, and (1) expresses even parity. Neither residue endpoint is possible. The square cuts exclude the two possible higher contributions. The third powers exceed $2^b$ at these widths. Conversely, a divisor in the box gives one of the two primes, so the same argument applies in reverse.

**Theorem.** For each fixed nonnegative integer $K$ there is a deterministic polynomial-time procedure using only $N,i,j$ and the equal-width promise that is always correct when it gives a definite answer and gives a definite answer whenever
$$
                           M\le b^K N^{1/19}.                   \tag{2}
$$
It can also succeed outside (2). No oracle for $M$ is required. It does not traverse the retained integers or form either binomial. If it finds a proper factor it can answer all the queries.

## 2. The lattice and the tiles

If the interval is empty return yes. Put $W=U-L+1$. Every allowed $y$ is larger than $\sqrt{N/2}$, since $y>N/X$ and $y>X/2$. If $W\le1024 b^K\lceil N^{1/4}\rceil$, search the whole interval by [note 08](08-two-intervals-and-small-roots.md). Any proper divisor found suffices. An exhaustive miss gives yes.

Otherwise the retained integers correspond one-to-one with points in the closed box
$$
           [L,U]\times[1,N-1]\times[1,N-1]
$$
of the lattice coset with offset $(1,A,B)$ and basis
$$
         (2,2A,2B),\quad(0,2N,0),\quad(0,0,2N).
$$
Its determinant is $8N^2$. Enlarge the box outwards by half a unit at each face, taking the open box. The integral points are unchanged.

In each integer interval $[l,u]$ group integers $n$ by nearer end, breaking ties to the left, and by the power of two $s$ satisfying
$$
             s\le\min(n-l+1,u-n+1)<2s .
$$
Each group is an integer interval. Take its closed convex hull, including singleton intervals. After division by $s$ its length is at most one and it has distance at least $1/2$ from either face of the enlarged interval in this scaling. Form the $O(b^3)$ product tiles with these coordinate scalings. They cover every integral point. The gaps between adjacent hulls contain no integers in the separated coordinate.

For each tile, apply exact parameter-$3/4$ LLL to the scaled basis, clearing a common denominator and restoring the scale. Write the resulting basis as $v_1,v_2,v_3$ and its Gram–Schmidt lengths as $\gamma_i$. Let $r$ be the largest index with $\gamma_r\le1/100$, or zero if none qualifies. Standard reduction gives
$$
 \gamma_i\le 2^{(j-i)/2}\gamma_j\quad(i\le j),
 \qquad \|v_i\|\le 2\gamma_i.
$$
The latter follows by summing the squares of the at most two size-reduced contributions. In particular the first $r$ vectors have lengths at most $0.04$ and all later orthogonal lengths exceed $0.01$.

## 3. The case of three small directions

If $r=3$ the lattice is also fine on the scale of the entire enlarged box. Replace the three local denominators by $W,N-1,N-1$ respectively. This contracts every vector, and makes the outer box a unit cube. The centered fundamental parallelepiped of this same basis has radius at most $0.06$. Every point of the central subcube of side $1/2$ belongs to a translate centered at a coset point inside the unit cube. Comparing volumes gives
$$
             M\ \ge\ \frac{W(N-1)^2}{64N^2}\ \ge\ W/256 .
$$
At the current $W$ this contradicts (2). The algorithm is therefore free to abstain in this case. An implementation can continue trying the other tiles for a split.

## 4. Covering the other slices by at most two integer parameters

For $r\le2$ enumerate the coefficients of $v_3,\ldots,v_{r+1}$ backwards. At step $j$, subtract the offset and chosen higher terms from the tile midpoint and project onto $v_j^*$, the orthogonalized vector. The candidate integer coefficient differs from the projected coordinate by at most $\sqrt3/\gamma_j$. This follows because a tile has diameter at most $\sqrt3$ and earlier basis vectors project to zero. There are a bounded number of choices in each of at most three steps. Test the real intersection of each resulting affine slice with the closed tile by rational linear inequalities in fixed dimension. Discard empty intersections. All these operations have polynomial bit cost, using squared quantities for length tests.

Write $o$ for the offset after fixing the higher coefficients. Choose a rational point $c$ of the intersection and solve
$$
                            c-o=\sum_{i\le r} a_i v_i .
$$
Every integral coset point in this slice of the tile has free coefficients
$$
     \operatorname{round}(a_i)+t_i,\qquad
                  |t_i|\le H_i=\lceil10/\gamma_i\rceil .
$$
Indeed the last coefficient differs from $a_r$ by at most $\sqrt3/\gamma_r$. For two coefficients the first discrepancy is bounded by $\sqrt3/\gamma_1+\sqrt3/(2\gamma_2)$ by size reduction. The length comparison and rounding leave ample margin.

Conversely the choices $|t_i|\le\lfloor1/(64\gamma_i)\rfloor$ about these same rounded centers all lie in the *enlarged original box*. Their distance from $c$ in tile coordinates is at most
$$
       \sum_{i\le r} 2\gamma_i\big(1/(64\gamma_i)+1/2\big)
                        \le 3(1/32+0.02)<1/2 .
$$
They are distinct by independence. Since $2\lfloor x\rfloor+1\ge x$ for $x\ge0$ and $H_i\le11/\gamma_i$, for every retained slice
$$
                       \prod_{i\le r}H_i\le 2^{20}M.             \tag{3}
$$
Here $704^2<2^{20}$, and rank zero has one actual point if it survives the intersection test. It is immaterial if the inner choices leave the particular tile. The count in (3) is global.

## 5. Producing the affine forms and deciding

Undo the scalings and read the first coordinate of the rounded offset and basis. This gives a public integral affine form $F(t)$ equal to $y$ at every covered candidate. Test a constant directly by gcd. If the product of bounds exceeds $2^{20}b^K N^{1/19}$, mark the slice unresolved. This test is exact by taking nineteenth powers. Otherwise use the univariate result for one variable and [the quartic bound of note 148](148-two-coordinates.md) with polynomial subdivision for two. For a nonunit slope take its proper gcd if possible, with the constant case handled modulo $N$. These algorithms are bounded procedures that verify their proposed factors. A qualifying point guarantees a split. The box used for them can include extra points outside the tile or even outside (1). Any proper split settles the original query by evaluation at both primes.

After a split return the actual answer. With no split and some unresolved tile or slice, abstain. With no split and none unresolved, return yes. A genuine missed prime would have produced an included point with $F(t)=y>\sqrt{N/2}$ dividing $N$, and hence would have forced a split. Sections 3 and 4 ensure that under (2) no abstention is needed. There are polynomially many tiles, a bounded number of retained slices per tile and polynomial bit cost for each. This proves the theorem.

The construction separates the algorithm's two costs. The covering cost depends on the dimension and the bit lengths. The small-root cost depends on the product of the widths within a slice. A single narrow interval can be handled all the way to $b^K N^{1/4}$ by the first test. The new condition concerns the total count even when the allowed interval itself is wider.

## 6. Checks and limits

The [cofactor census](cofactor-screen.csv) examined all 4,041 distinct equal-width prime pairs at widths 4 through 10. Of 436,152 queries left mixed by note 146, 1,204 had no candidate, 1,619 had one and 6,200 had two through four. Among these 9,023 queries direct divisibility checks yielded 7,498 yes and 1,525 no, all in agreement with independent base-prime carries. On 308 different products at least one of those short lists contained a divisor. A separate test rejected 974 mixed queries because no odd cofactor candidate and its real partner were both covered. This count can overlap the others. It used direct enumeration, and has no polynomial-time guarantee here.

The [geometric test](cofactor-tiles.csv) checked the backwards coefficient bounds on 16,039 candidate occurrences in 4,099 occupied tiles on 24 generated inputs. These included 6,542, 1,269, 7,001 and 1,227 occurrences respectively of ranks zero through three. Exact rational arithmetic verified membership, reduction bounds and the coefficient estimates. The test used known points to check their inclusion and used the projected midpoint for the free coordinates. It did not run every possible empty slice or the subsequent small-root algorithm. The [separate small-root experiments](148-two-coordinates.md) used constructed forms. No end-to-end large-input success rate follows from either test.

For ordinary products many mixed queries can leave a dense set. When $r=3$ the lower bound on $M$ proves a limitation of this particular sparsity criterion. It says nothing about the minimum cost of deciding the original predicate. Neither equal widths nor the sparsity hypothesis has been removed from the theorem.

## 7. A dense case with an exact target

Let $w\ge6$, $p<q$ and
$$
          \frac38<\frac N{X^2}<\frac25,\qquad i=j=w+1.
$$
At either prime only the first level matters. Its floor is 2 or 3. It is 3 precisely below $2X/3$. Since $p<\sqrt N<2X/3$, the whole query reduces to
$$
 \boxed{\quad N\mid C_{w+1}^2
       \quad\Longleftrightarrow\quad 3q<2X
       \quad\Longleftrightarrow\quad 6X(p+q)<4X^2+9N .\quad}
$$
For the second equivalence take the sign of $(2X-3p)(2X-3q)$. The first factor is positive. Equivalently one seeks the sign of one explicit difference involving the unknown sum.

Every such product is mixed in the continuous model. Both factors near $\sqrt N$ give yes and one near $X/2$ puts its partner above $2X/3$, giving no. Moreover the surviving integers are **exactly** the odd $y$ in
$$
                           X/2<y<3N/(2X).
$$
Indeed the corresponding $N/y$ lies above the threshold and still inside the width interval. The upper endpoint exceeds $9X/16$. Thus $M\ge X/32$ and this whole range eventually escapes (2) at every fixed $K$. The larger initial univariate window bound also fails asymptotically. This is a family where the size estimates do not suffice. It is no hardness assertion.

At $w=8$,
$$
  24\,881=139\cdot179,\qquad 24\,883=149\cdot167 .
$$
The products differ only at bit 1, numbering the units bit zero. Their answers at $(9,9)$ are no and yes respectively because $3\cdot179>512>3\cdot167$. Even knowing every other bit leaves that query ambiguous for this pair.

The [dense-interval census](cofactor-dense.csv) contains 6,969 products at widths 6 through 13, of which 2,179 gave yes and 4,790 no. There were 15 pairs of products two units apart with opposite answers. Six of those differed only at bit 1. The statement concerns the specified finite pairs and does not assert an infinite supply of such neighbors. All products in this census use the equal-width promise. This test gives a precise target for future work on dense cases, even before considering higher levels or repeated factors.
