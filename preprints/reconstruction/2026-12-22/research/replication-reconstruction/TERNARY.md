# First wins with scores zero, one and two

**Graviterra** · Independent composition

[Prior work audit](PRIORITY.md) · [Earlier score construction](GEOMETRY-COST.md) · [Exact tests](checks/ternary.py) · [Recorded values](checks/ternary.log)

This written refinement emerged from comparing the earlier cost argument to the literature on ill-conditioned matrices. It measures how long it can take to expose a label even when **every** label is eventually exposed against all the others. It is a statement about numerical representations of the identity closure.

## 1. Statement

Let $T(r)$ be the largest finite first-win cost over tables with $r$ probes, one root and between one and $r$ rivals, with entries in $\{0,1,2\}$. If the root's scores minus the rivals' are the rows of $D$, this cost is
$$
 \tau(D)=\min\{\mathbf1^\mathsf T c:c\in\mathbb Z_{\ge0}^r,\ Dc>0\}.
$$
Let $T_{\rm id}(r)$ impose the additional condition that every label can win strictly over all the others. This is equivalent to identity closure at unlimited budget and also implies pairwise distinguishability in one copy.

**Theorem.** As $r\to\infty$,
$$
 \tfrac12r\log r-O(r^{7/12})\ \le\ \log T_{\rm id}(r)
 \ \le\ \log T(r)\ \le\ \tfrac12r\log r+O(\log r).
$$
In particular $T_{\rm id}(r)^{1/r}/\sqrt r$ and $T(r)^{1/r}/\sqrt r$ both tend to one. The earlier error term $O(r)$ in the logarithm does not give this limit. No assertion of a multiplicative $1+o(1)$ estimate for $T(r)$ is intended.

Take any Hadamard order $b\ge4$, any $m\ge b+1$ with $m$ odd if $b=4$, and $n=bm$. The construction below uses $n$ probes and $n$ rivals. The first cost of the root is exactly
$$
              L=b^{n-2m+2}\left(1+b+\cdots+b^{m-1}\right)^2>b^n.
$$
At $L-1$ the only nontrivial implication is the one from the entire set of rivals to the root. At $L$ the closure is the identity. Both are convex geometries. For $b=4,m=5$, twenty probes and twenty rivals give the exact cost **1,950,871,453,696**.

### What the literature already implies

[Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=14) construct sign matrices with very large inverses. The sign optimization of [Hansen et al., Lemmas 17–18](https://arxiv.org/pdf/1206.1751#page=9) makes the inverse row and column sums nonnegative, with total $S$ at least the largest absolute entry. The inverse times the ones vector is then a rational winning count vector. Clearing denominators gives an integer win. Conversely any integer win satisfies $Dc\ge\mathbf1$, hence costs at least $S$ by left multiplication with $\mathbf1^\mathsf TD^{-1}$.

For a sign matrix one can keep just the distinct maximal negative row supports. Each such constraint implies the discarded constraints with smaller negative support. If there are negative entries, using one copy of every column in a retained support exposes that rival by maximality, since a different retained support misses at least one selected column. Thus the earlier order $\tfrac12r\log r+O(r)$, even with identity closure, is close to a direct corollary. The sharper result below uses zeros in the gain matrix, attains a sublinear error, and gives the exact integer optimum of an explicit family.

## 2. Upper bound for arbitrary three-level tables

Minimize the total of real nonnegative counts subject to $Dc\ge\mathbf1$. This is feasible by the existence of a finite win and has an optimal vertex by compactness of bounded cost sublevels. If $p$ counts are positive at that vertex, choose $p$ independent tight rival comparisons on those coordinates. Denote their invertible matrix by $A$. The positive counts equal $A^{-1}\mathbf1$. Multiplying by $|\det A|\ge1$ and keeping the other counts zero gives a feasible integer word with cost
$$
 |\det A|\,\mathbf1^\mathsf T A^{-1}\mathbf1
   =\left|\det\begin{pmatrix}A&\mathbf1\\-\mathbf1^\mathsf T&0\end{pmatrix}\right|.
$$
For each of the first $p$ columns let $s$ be the root's score on that probe. Subtract $s-1$ times the last column from that column. In the upper block the entries become one minus the corresponding rival score. All entries now belong to $\{-1,0,1\}$. Applying Hadamard's determinant bound to the rows gives cost at most $\sqrt p\,(p+1)^{p/2}\le\sqrt r\,(r+1)^{r/2}$. This proves the upper bound.

## 3. A matrix assembled from a directed tour

On $m$ blocks numbered cyclically take all directed edges of offsets $\pm1,\ldots,\pm b/2$. They are distinct and loopless. Start at zero and traverse the forward cycle of offset $1$. Traverse an Euler circuit of all offsets other than $\pm1$ from zero back to zero, then finish with the reverse cycle of offset $-1$. The middle graph is balanced and connected. For $b=4$ use oddness of $m$, and otherwise offsets $2,3$ generate the cyclic group.

Let $s_1,\ldots,s_n$ be the tails of the successive edges. Every block occurs $b$ times, and the first $m$ and last $m$ positions each visit every block exactly once. Divide $n$ coordinates into these $m$ blocks of size $b$. For each position $j$ put a column $h_j$ of a Hadamard matrix in block $s_j$, zero elsewhere, assigning different columns on successive visits to a block. Thus
$$
                 h_i^\mathsf T h_j=b\,\mathbf1_{\{i=j\}}.
$$
Take the open chain of consecutive visits, omitting the closing transition from the last tail to the first. Put
$$
       N=\sum_{j=1}^{n-1}h_{j+1}h_j^\mathsf T,\qquad F=I-N .
$$
Every ordered pair of blocks occurs at most once and none is a loop. Thus $F$ has entries in $\{-1,0,1\}$. The vectors $h_j$ form a basis. In it $N$ sends $h_j$ to $b h_{j+1}$ except that it sends the last to zero. Therefore $\det F=1$ and
$$
        F^{-1}=I+\sum_{1\le j<i\le n} b^{i-j-1}h_i h_j^\mathsf T. \tag{1}
$$

### Making every inverse entry positive

Define the full sign vectors
$$
       w=\sum_{j=1}^m h_j,\qquad z=\sum_{i=n-m+1}^n h_i.
$$
Consider entry $(u,v)$ of (1). The term of largest exponent uses the last visit $i_0$ to the block of $u$ and the first visit $j_0$ to the block of $v$. Its sign is $z_u w_v$. The gap $i_0-j_0$ is at least $n-2m+1\ge11$. For a gap smaller by $a$, at most $a+1$ terms can occur, since $(i_0-i)+(j-j_0)=a$. Relative to the leading magnitude the remaining sum, including the identity term, is bounded by
$$
        b^{-10}+\sum_{a\ge1}(a+1)b^{-a}
          = b^{-10}+(1-1/b)^{-2}-1
          \le 4^{-10}+7/9<1.
$$
Consequently
$$
        D=\operatorname{diag}(w)\,F\,\operatorname{diag}(z)
          \quad\text{has}\quad D^{-1}>0
$$
entrywise. The inverse is integral. By orthogonality,
$$
 \begin{aligned}
 \mathbf1^\mathsf T D^{-1}\mathbf1
 &= z^\mathsf T F^{-1} w
  = \sum_{i=n-m+1}^n\sum_{j=1}^m b^{i-j+1}\\
 &= b^{n-2m+2}\left(\frac{b^m-1}{b-1}\right)^2=L .
 \end{aligned}
$$

## 4. Turning the inverse into a disappearing premise

Score the root one in every test and rival $i$ by $1-D_{ij}$ on test $j$. Every integer win has $Dc\ge\mathbf1$. Thus $c\ge D^{-1}\mathbf1$ by positivity of the inverse, and $D^{-1}\mathbf1$ itself is an integer win of cost $L$.

For each rival $i$ use $v_i=D^{-1}(\mathbf1-e_i)$. This is a positive integer word beating every other rival, and costs at most $L-n$ since the omitted inverse column has $n$ positive integer entries. Thus every rival is needed to block the root at $L-1$.

There is a $j$ with $D_{ij}=-1$. Otherwise the nonzero nonnegative row of $D$ times the strictly positive inverse would be strictly positive everywhere, contrary to the off-diagonal zeros in $I$. At $v_i+e_j$ the root's gain against $i$ is $-1$, with all other gains nonnegative. So $i$ wins uniquely before $L$. Every rival remains exposed at every subsequent budget, proving both closure statements. In fact the single implication persists from at latest $L-n+1$ through $L-1$.

To treat all large $r$, choose the largest Hadamard order $b$ with $b(b+1)\le r$. By [Brent, Osborn and Smith, §2, equation (2)](https://maths-people.anu.edu.au/brent/pd/rpb253.pdf#page=4), using Livinskyi's result, gaps near $x$ are $O(x^{1/6})$. Hence $b=\sqrt r-O(r^{1/12})$. Take $m=\lfloor r/b\rfloor\ge b+1$, so $n=bm>r-b$. Duplicate probes to reach $r$ without changing any budget. Then
$$
         \log L> n\log b
           =\tfrac12r\log r-O(r^{7/12}+\sqrt r\log r)
           =\tfrac12r\log r-O(r^{7/12}).
$$
This proves the theorem. On the subsequence $r=b(b+1)$ the lower error is only $O(\sqrt r)$. ∎

### The same implication can persist for nearly the entire experiment

**Stronger bound.** For every admissible $b,m$ the sole nontrivial implication is already present by cost $4b^{2m+3}$ and remains the only one through $L-1$. This upper bound on the start is below $L$. For $m=b+1$ it is $\exp(O(\sqrt n\log n))$, whereas $\log L=\tfrac12 n\log n-O(\sqrt n)$. The [twenty-probe check](checks/ternary.log) certifies the whole interval from 178,352,553 through 1,950,871,453,695. The starting budget is sufficient, with no assertion that it is earliest.

Put $W=\operatorname{diag}(w)$, $Z=\operatorname{diag}(z)$, $B=D^{-1}$. Use the following decomposition.
$$
 \begin{aligned}
     u&=Z\sum_{j=1}^n b^{j-1}h_j,&
     v&=W\sum_{j=1}^n b^{-j}h_j,\\
     B&=uv^\mathsf T+E,&
     E&=-Z\sum_{i<j}b^{i-j-1} h_i h_j^\mathsf T W .
 \end{aligned}
$$
The identity follows from (1) since $\sum h_i h_i^\mathsf T/b=I$. Grouping by $j-i$ gives $\|E\|_2\le\sum_{a\ge1}b^{-a}=1/(b-1)$ in operator norm. Indeed the matrices $\sum_i h_i h_{i+a}^\mathsf T/b$ are partial shifts in an orthonormal basis. The first and last visits dominate the geometric tails. Thus for $S=\sum_{j=1}^m b^{1-j}$ we have
$$
 u_{\min}\ge\tfrac23 b^{n-m},\qquad
 \tfrac23 b^{-m}\le v_i\le 1/(b-1),\qquad
 \mathbf1^\mathsf T v=S,\qquad\mathbf1^\mathsf T u=b^n S .
$$
The sums follow by orthogonality as in Section 3.

For each rival $i$ construct a short word with strictly negative gain only there. Let $M=b^2$, $k=\lceil MS/v_i\rceil$ and $g_0=M\mathbf1-k e_i$. Then
$$
      -v_i< v^\mathsf T g_0\le0,\qquad
           3M\le k\le2M b^m+1.
$$
Set $\eta=b^{-n+2m+3}$. Take $t$ to be the least multiple of $\eta$ at least $\eta-v^\mathsf T g_0$. We have $0<t<2\eta+v_i<1$, since $n-2m-3\ge7$. Use its finite base-$b$ expansion
$$
      t=\sum_{j=2}^{n-2m-2} d_j b^{1-j},\quad 0\le d_j<b,\qquad
      g=g_0+\sum_{j=2}^{n-2m-2} d_j W h_j .
$$
Since $v^\mathsf T W h_j=b^{1-j}$, the corrected scalar satisfies $\eta\le v^\mathsf T g<2\eta$. Each coordinate changes by at most $b(b-1)$, since its block occurs $b$ times. Thus $g$ is negative at $i$ and strictly positive elsewhere. Moreover
$$
       \|g\|_2\le 2M\sqrt n+k\le3M b^m
$$
using $2\sqrt n+1\le b^m$. It follows that $\|Eg\|_\infty\le M b^m$. Every coordinate of $Bg$ is strictly positive since $u_{\min}\eta\ge\tfrac23 b^{m+3}> M b^m$. This is an integer count vector of cost
$$
         \mathbf1^\mathsf T B g < 2\eta b^n S+n b^{m+2}<4 b^{2m+3}
$$
using $S<4/3$ and $n\le b^m$. Its gains are exactly $g$. Hence it exposes rival $i$ against everyone and witnesses a strict win for the root against all rivals except $i$. Using these words for all $i$ proves the claimed interval. ∎

## 5. Two checks on the interpretation

**Large inverses.** The largest entry of $D^{-1}$ is at least $L/n^2$, by averaging. This is an inverse of a unimodular matrix whose entries may be negative, zero or positive. The denominator divisibility that limits matrices with only the two signs does not apply here.

**Matrix game comparison.** For $s\ge1$ take the square payoff matrix $G=\operatorname{diag}(D,I_s)$ with row maximizing and column minimizing. Its value is $1/(L+s)$ and its optimal column and row strategies are
$$
        \frac{G^{-1}\mathbf1}{L+s},\qquad
        \frac{\mathbf1^\mathsf TG^{-1}}{L+s}.
$$
Both are strictly positive probability vectors and equalize all pure strategies. Any optimal opponent must therefore also equalize them, so invertibility gives uniqueness. Every numerator is a positive integer, with an entry one from the identity block. Thus both players have patience $L+s$, where patience is the reciprocal of the smallest positive probability. This is the standard inverse argument of [Hansen et al., Theorem 8](https://arxiv.org/pdf/1206.1751#page=5). For every large target size $r$ apply Section 4 at $r-1$ and set $s=r-n$. The resulting lower bound $r^{r/2}\exp(-O(r^{7/12}))$ for win–lose–draw games improves the exponential loss in [their Theorem 2](https://arxiv.org/pdf/1206.1751#page=3). This comparison is with that specific theorem. It is not an assertion of priority over all later work. The large cost in Section 4 requires no game-theoretic premise.

**Verification.** [The exact check](checks/ternary.py) constructs tours for six choices with $n=20,28,72,80,156,168$. It checks the Hadamard identities, the full matrix product $DD^{-1}=I$, strict inverse positivity, the exact cost and an early exposure for every rival. The [recorded output](checks/ternary.log) is reproducible using the [instructions](checks/README.md). This is finite verification of the formulas, with no enumeration of all words and no Lean proof claimed.
