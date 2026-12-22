# The exact delay forced by pairwise prohibitions

**Graviterra** · Independent composition

## 1. The sharp bound

**Theorem 1.** Let $g$ be an $m$ by $n$ real matrix with every row sum strictly positive. Suppose that on every nonempty subset of at most $h$ columns at most one row has strictly positive sum. For integers $m\ge1$ and $h\ge2$,
$$
 \boxed{\displaystyle n\ \ge\ T_h(m)=1+h+\cdots+h^{m-1}
                  =\frac{h^m-1}{h-1}.}
$$
Equality is possible even when columns can be repeated in the tests. The lower bound uses only subsets of distinct column positions.

In a score experiment, let row $i$ record the score of one fixed root minus that of leaf $i$ on each slot of a successful word. If no word through budget $h$ beats any pair, Theorem 1 gives the exact shortest possible joint win. It allows unequal positive gains, arbitrary real scores and any number of probe types. In particular the three-slot answer is $(3^m-1)/2$.

| Leaves $m$ | $h=2$ | $h=3$ | $h=4$ | $h=5$ |
|---|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 |
| 2 | 3 | 4 | 5 | 6 |
| 3 | 7 | 13 | 21 | 31 |
| 4 | 15 | 40 | 85 | 156 |
| 5 | 31 | 121 | 341 | 781 |
| 6 | 63 | 364 | 1,365 | 3,906 |

**Construction.** Put $q=h-1$. Type $i$ has gain $1$ on row $i$, gain $-q$ on later rows and zero on earlier rows. Use $h^{i-1}$ columns of type $i$. Each row sum is exactly one. To beat a pair $i<j$ takes at least one type $i$ and $q+1$ of type $j$. On any ordered target, the least counts minimize successively by taking one plus $q$ times the sum of preceding counts. Thus the same experiment attains the bound on every target. The scores can be nonnegative integers. Give the root score one and subtract the indicated gains to obtain each leaf score. A separate private test for each leaf can expose it against all other labels without helping the root.

### A geometric restatement

On a simplex with $n$ vertices, suppose $m$ open affine halfspaces contain its barycenter. If $n<T_h(m)$, some face on at most $h$ vertices has barycenter in at least two of the halfspaces. The threshold is sharp. Apply the theorem to the values of defining affine functions on the vertices. Conversely arbitrary rows are the values of affine functions on a simplex. This statement includes vertices as one-vertex faces.

The result is constructive. If all row totals are positive and $n$ is below the bound, the proof locates a set of at most $h$ columns witnessing the common positivity.

## 2. Why the count is forced

The proof also works when only specified pairs are prohibited. Let $G$ be the graph of these pairs on the $m$ rows. For this version assume that a single column is positive on at most one row. The assumption follows from Theorem 1's hypotheses for a complete graph. For every edge $ij$, no subset of at most $h$ columns is positive on both $i$ and $j$.

Discard columns positive nowhere. This preserves the positive row totals. A remaining column belongs to its unique positive row. For row $i$ sort its $k_i$ columns by positive gain
$$
 p_i(1)\ge p_i(2)\ge\cdots\ge p_i(k_i)>0.
$$
All other entries on this row are nonpositive, and their negatives are called losses. The sum of all losses on $i$ is strictly smaller than $\sum_{s=1}^{k_i}p_i(s)$.

### Activating columns

Initially just the first column of each row is active. Write $x_i$ for the length of the active prefix of row $i$. We maintain the following facts.

1. The gains at ranks $1,\ldots,x_i-1$ are paid for by losses on row $i$ from columns of other rows. Their sum is at most the sum of the assigned losses.
2. A column of $i$ can supply its loss against $j$ at most once, and can independently supply its loss against every other neighbor. Availability is recorded separately on each edge.

Whenever enough unused loss on row $i$ is found to pay for $p_i(x_i)$, increase $x_i$ by one. There must be another column to activate. Otherwise all the positive gain on the row would be paid for, contradicting its strictly positive total.

### One operation on an edge

When $ij$ has an available active column at each endpoint, start a set $B$ with one such column of each. Write $a_i,a_j$ for the two active prefix lengths at the start of the operation.

While $|B|\le h$, at least one of the two rows, say $i$, has nonpositive sum on $B$. If $b_i$ columns of $i$ have been newly activated in this operation, the positive columns of $i$ in $B$ consist of its chosen starting column and exactly those $b_i$ new ones. The sum of their gains is at least
$$
                 \sum_{r=a_i}^{a_i+b_i}p_i(r).
$$
The starting column has rank at most $a_i$, and the new ranks are $a_i+1,\ldots,a_i+b_i$. Hence the columns of $j$ in $B$ supply enough loss on $i$ to pay for all $b_i$ gains charged here so far **and one more**. Activate one more column of $i$ and append it to $B$. If row $j$ is chosen, interchange the names.

This is cumulative accounting. On a repeated visit to the same row, the displayed sum includes every earlier charge in this operation. A loss used in an earlier operation on this edge is never available again. Freshly activated columns are new positions, so $B$ really is a set even for the distinct-column version.

The operation ends at $|B|=h+1$ after exactly $q$ activations. Mark all columns in $B$ except the one appended last as used on this edge. The last one has supplied no loss yet. Leaving it available is essential for the bookkeeping below.

If the last activation is on $j$, call this an operation from $i$ to $j$. It activates $A\ge1$ columns on $j$ and $B'=q-A$ on $i$. It uses $B'+1$ columns of $i$ on this edge and $A$ columns of $j$. So it reduces the number of available active columns of $i$ on this edge by one and leaves that number at $j$ unchanged. All new active columns are available on the other incident edges.

Repeat on any eligible edge until none remains. Each operation activates $q$ columns, so termination follows from $x_i\le k_i$.

### The orientation certificate

Let $v_{ij}$ count all activations at $j$ made on the edge $ij$, regardless of the operation directions. Write $b_{ij}$ for the number of operations from $i$ to $j$. At termination,
$$
 \begin{aligned}
 x_i &=1+\sum_{j\sim i}v_{ji},\\
 v_{ij}+v_{ji}&=q(b_{ij}+b_{ji}),\qquad v_{ij}\ge b_{ij},\\
 \#\{\text{used columns of }i\text{ on }ij\}&=v_{ji}+b_{ij}.
 \end{aligned}                                      \tag{1}
$$
Orient $i\to j$ if $i$ has no available active column on this edge, breaking a possible tie arbitrarily. At least one side is exhausted. For every oriented edge, (1) yields
$$
 \begin{aligned}
 v_{ij}&\ge b_{ij}=x_i-v_{ji}
      =1+\sum_{k\sim i,\ k\ne j}v_{ki},\\
 v_{ij}&=q x_i-hv_{ji}+q b_{ji}.
 \end{aligned}                                      \tag{2}
$$
The orientation is acyclic. Along a directed cycle each forward count would strictly exceed the preceding one by the first line. This argument also shows that along any directed path successive forward counts increase strictly.

### Summing the certificate on a complete graph

Number rows in the resulting topological order, so directions run from smaller to larger indices. Put $S_j=x_1+\cdots+x_j$ and $S_0=0$. By (1) and (2),
$$
 S_j=1+hS_{j-1}+
       \sum_{k>j}v_{kj}
       -h\sum_{i<j}v_{ji}
       +q\sum_{i<j} b_{ji}.
$$
For each $i<j$, the reverse transfer $v_{ji}$ enters at $i$ with coefficient one and at $j$ with coefficient $-h$. Iterating gives the exact identity
$$
 \boxed{\displaystyle
 n-T_h(m)=n-S_m+
  \sum_{i<j} h^{m-j}
     \left[(h^{j-i}-h)v_{ji}+q b_{ji}\right].}       \tag{3}
$$
Every term on the right is nonnegative. Here $n-S_m$ includes all columns discarded at the beginning. This proves Theorem 1. ∎

## 3. Equality and near equality

Formula (3) provides a stability statement in terms of the actual columns of a winning word.

**Corollary 2.** Let $D=n-T_h(m)$. In any run of the construction, at most $D$ columns are discarded or left inactive. For $i<j$ the number $b_{ji}$ of reverse operations is at most $D/((h-1)h^{m-j})$. For $j\ge i+2$ the reverse transfer $v_{ji}$ is at most
$$
 \frac{D}{h^{m-j}(h^{j-i}-h)}.
$$
In particular an early reverse operation costs exponentially more columns than a late one.

For exact equality, all operations follow the final order and only consecutive vertices can receive transfers in the reverse direction. Write $z_i=v_{i+1,i}$ and $z_0=z_m=0$. The actual numbers of positive columns satisfy
$$
 k_i=h^{i-1}+z_i-z_{i-1},\qquad
 0\le z_i\le (h-2)(h^{i-1}-z_{i-1})\quad(i<m).
$$
Indeed (3) gives $k_i=x_i$ and removes all other corrections, so $S_i=T_h(i)+z_i$. On $i\to i+1$ there are $k_i-z_i$ forward operations, each sending at most $h-2$ activations backward. For $h=2$ the counts are necessarily powers of two. For $h=3$ they are nondecreasing in this order since $k_{i+1}-k_i\ge3z_{i-1}+z_{i+1}$.

The corrections are real phenomena. At $h=3$ take columns $(4,-1)$, $(1,0)$ and two copies of $(-2,1)$. Each row sums to one. If the count of the first type is positive, a win on the second row needs at least two of the last type. At length three this leaves the first sum zero. Without the first type, winning the second row requires a last type, and at most two copies of $(1,0)$ cannot overcome its loss. Thus the first success has length four and the two rows each own two positive slots. The conditions above are necessary. They do not claim every sequence of corrections satisfying the inequalities is realizable.

## 4. When only some pairs are prohibited

Let $G$ be any finite graph with the assumptions of Section 2. Define its weighted clique count by
$$
 K_q(G)=\sum_{\varnothing\ne C\text{ a clique}}q^{|C|-1}.
$$
For an acyclic orientation $D$ let $P_q(D)$ sum $q^\ell$ over all directed paths of $\ell$ edges, including the individual vertices. A transitive orientation is an acyclic orientation containing $i\to k$ whenever it contains $i\to j\to k$. A graph admitting one is called a comparability graph.

**Theorem 3.** If $M_h(G)$ denotes the least length of a joint win under these constraints, then
$$
 K_q(G)\le M_h(G)\le \min_D P_q(D).
$$
The lower bound is attained **if and only if** $G$ is a comparability graph. For such a graph one experiment attains the exact minimum on every induced subgraph simultaneously. For a complete graph the clique count is $T_h(m)$.

**Upper bound.** For each vertex use a column with gain one there, gain $-q$ at its out-neighbors, and zero elsewhere. Beating an oriented pair needs at least $h+1$ slots. In a topological order the least counts for a target $S$ satisfy
$$
 c_j=1+q\sum_{i\in S,\ i\to j}c_i\quad(j\in S).
$$
These count the weighted paths ending at $j$ in $D[S]$. If the orientation is transitive, the vertex sets of directed paths are precisely the nonempty cliques, once each, also on every induced subgraph.

**Lower bound.** Run Section 2 and fix a topological order. Expand $\sum_j x_j$ along incoming edges by (1) and (2), keeping only chains that form cliques. Here are the details to track the negative terms.

For every increasing clique $C$ starting at $j$, multiply the first line of (1) for $j$ by $w_C=q^{|C|-1}$. Keep the constant term, every outgoing reverse transfer $v_{kj}$ for $j\to k$, and those incoming terms $v_{ij}$ where $i\to j$ and $\{i\}\cup C$ is a clique. Keep the other incoming terms as nonnegative remainders. For the retained incoming terms use (2). When the identities are added over all cliques, the terms $q w_C x_i$ cancel the left sides for the cliques $\{i\}\cup C$. Each nonsingleton clique appears exactly once this way. The remaining left side is $\sum_j x_j$.

The constants sum to $K_q(G)$ and the terms involving $b_{ji}$ are nonnegative. Each negative term $-h w_C v_{ji}$ is canceled by the positive reverse transfers at the two cliques
$$
                       \{i\}\cup C,\qquad
                       \{i\}\cup(C\setminus\{j\}).
$$
Their weights are $q w_C,w_C$ respectively. For this edge the first family contains $j$, and the second omits $j$, so no positive transfer is used twice. This proves the lower bound.

If $i\to j\to k$ lacks $i\to k$, then $i$ and $k$ cannot be adjacent by acyclicity. The incoming remainder for the clique $\{j,k\}$ therefore includes $q v_{ij}\ge q$ by (2). Thus equality forces transitivity. More quantitatively, for the orientation produced by the algorithm the excess above $K_q(G)$ is at least $q$ times the number of induced directed paths of two edges. This completes the proof. ∎

For $h=2$ the argument is even simpler. Each operation has one activation and no reverse transfer on that operation. On a terminal edge $i\to j$, (2) gives $v_{ij}\ge1+\sum_{k\to i}v_{ki}$. Iteration gives the full path lower bound, even for noncomparability graphs. The general graph comparison in Theorem 3 by itself does not assert that the full path bound is always optimal for $h>2$.

## 5. An exact answer on graph subdivisions

Write $s=|V(G)|$, $e=|E(G)|$ and $\mu(G)=e-\operatorname{MaxCut}(G)$. Thus $\mu(G)$ is the least number of edges that must be deleted to leave a bipartite graph.

**Theorem 4.** Every finite graph satisfies
$$
                 M_h(G)\ \ge\ s+qe+q^2\mu(G).             \tag{4}
$$
Equality holds whenever $G$ is obtained from a simple graph by replacing every edge with a path of length at least two, with all interiors fresh and disjoint. The lengths may vary. In particular an odd cycle of length $s\ge5$ has exact cost $hs+(h-1)^2$.

**Proof.** In the orientation from Section 2 let $d_i$ be the outdegree of $i$. Call an edge $i\to j$ marked when $d_i\ge2$ and $d_j\ge1$. Since every operation activates $q$ columns, (1) gives
$$
 \begin{aligned}
 S:=\sum_i x_i
 &=s+q\sum_{i\to j}(b_{ij}+b_{ji})\\
 &\ge s+qe+q\sum_{i\to j}\sum_{k\sim i,\ k\ne j}v_{ki}\\
 &=s+qe+q\sum_{i\to j}\big(d_j v_{ij}+(d_i-1)v_{ji}\big).
 \end{aligned}
$$
On a marked edge the parentheses contribute at least $v_{ij}+v_{ji}\ge q$.

Every odd cycle contains a marked edge. Otherwise its edges would have to alternate around the cycle. More explicitly, orient the cycle as in the graph. It has no directed cycle, and the cyclic sequence of directions cannot alternate perfectly. A maximal run of at least two edges pointing the same way starts at a cycle source and continues through a vertex with an outgoing edge. Its first edge is marked. Removing the marked edges leaves no odd cycle, so there are at least $\mu(G)$ of them. This proves (4), even in the presence of triangles.

For the upper bound let $G$ be a subdivision as stated. Give each original vertex one of two colors. A path is consistent if the colors at its endpoints differ for odd length and agree for even length. Extending those colors to the interior needs zero monochromatic edges on a consistent path and at least one on an inconsistent path. One always suffices in the latter case, by alternating except at one edge. Thus the minimum possible number of inconsistent paths is $\mu(G)$.

Choose colors attaining that minimum. Let every original vertex of the first color be a source and every original vertex of the second color be a sink. On a consistent path direct edges so that the other vertices also alternate between sources and sinks. On an inconsistent path use exactly one interior vertex with one incoming and one outgoing edge. To do so, follow the prescribed direction from each endpoint, alternating up to the chosen interior vertex. The two incident edges there point along the same traversal of the path, since the endpoint colors are inconsistent.

The only vertices with both an incoming and an outgoing edge are these selected degree-two vertices, and no two are adjacent. Consequently the orientation is acyclic. It has exactly $\mu(G)$ directed paths of two edges and none longer. The orientation construction of Section 4 now gives equality. ∎

### Computational consequence

Fix **any** $h\ge2$. Given a finite graph $G$ and an integer $N$ written in unary, deciding whether $M_h(G)\le N$ is NP-complete. Hardness already holds for graphs in which each edge of an arbitrary input graph has been replaced by a path of length three.

Indeed start with the unweighted Max Cut problem of [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) on $H$. If $H$ has $r$ vertices and $t$ edges, this subdivision $G$ has $s=r+2t$, $e=3t$ and $\mu(G)=t-\operatorname{MaxCut}(H)$. A cut of size at least $K$ in $H$ exists exactly when
$$
                  M_h(G)\le r+2t+3qt+q^2(t-K).
$$
The bound has polynomial unary length for fixed $h$.

For membership, use $N$ candidate columns once each, padding a shorter witness by zero columns. All other columns of the experiment can be omitted. Guess at most one possibly positive row on each column. For every edge and every nonempty multiset of at most $h$ of the $N$ columns, guess one of its endpoints that fails. There are polynomially many such choices for fixed $h$. The required nonpositive inequalities are linear in the entries, as are the requirements that each row total be at least one. The latter normalization is possible by scaling rows positively. Rational linear feasibility is decidable in polynomial time. Conversely, feasible columns as independent probe types give the desired experiment, including repetitions. Private tests may be appended to expose the leaves. For the version testing only distinct positions, the same argument enumerates subsets instead, and both the lower bound and subdivision construction still apply.

## 6. The delay exponent recovers chromatic number

The preceding exact families have low chromatic number. Large delays persist even if the graph has no large clique.

**Theorem 5.** Let $G$ be a fixed graph on $s\ge1$ vertices, $\chi=\chi(G)$ its chromatic number and $q=h-1\ge2$. Put
$$
                    \alpha=\frac{\sqrt{5q^2+4q}-q}{2}.
$$
Then
$$
       \alpha^{\chi-1}\le M_h(G)
            \le \sum_{t=1}^{\chi}\binom{s}{t}q^{t-1}.
$$
In particular
$$
    M_h(G)=\Theta_G(h^{\chi-1}),\qquad
    1+\lim_{h\to\infty}\frac{\log M_h(G)}{\log h}=\chi(G).
$$
The exponent is exact. The formula does not assert that $M_h(G)$ is a polynomial.

**Proof of the upper bound.** Orient each edge from smaller to larger color in a proper coloring with $\chi$ colors. Every directed path uses at most $\chi$ vertices. At most one path can use a given vertex set, by a topological order. Apply the realization in Section 4.

**Proof of the lower bound.** Use the orientation from Section 2 and set
$$
       a_i=1+\sum_{k\to i}v_{ki},\qquad
       z_{ij}=v_{ji}\quad(i\to j),\qquad
       x_i=a_i+\sum_{i\to j}z_{ij}.
$$
We have $1<\alpha<q$ and $\alpha^2=q(1+q-\alpha)$. If $i\to j$ satisfies $a_j<\alpha a_i$, then by (2)
$$
 \alpha a_i>a_j\ge v_{ij}\ge
         q a_i+q\sum_{\substack{i\to k\\k\ne j}} z_{ik} - z_{ij}.
$$
Consequently $z_{ij}>(q-\alpha)a_i+q\sum_{k\ne j,\ i\to k} z_{ik}$. For any other successor $k$ this yields
$$
 a_k\ge v_{ik}\ge q a_i+q z_{ij}-z_{ik}
     >q(1+q-\alpha)a_i=\alpha^2 a_i.
$$
So there is at most one successor within the factor $\alpha$. When there is one, all other successors are beyond the factor $\alpha^2$.

Color the vertices in **reverse** topological order, starting the color indices at zero. Normally use $c_i=\lfloor\log_\alpha a_i\rfloor$. If the exceptional successor just described exists, use either $c_i$ or $c_i+1$ to avoid its already chosen color. All other successors have base index at least $c_i+2$. Without an exceptional successor every successor has base at least $c_i+1$.

The extra color still fits the global budget. For any edge $i\to j$,
$$
 n\ge x_i+x_j\ge a_i+z_{ij}+v_{ij}
      \ge a_i+q(x_i-z_{ij})\ge (1+q)a_i.
$$
Thus $c_i+1\le\lfloor\log_\alpha n\rfloor$ whenever the increment is needed. We have colored $G$ with at most $1+\lfloor\log_\alpha n\rfloor$ colors. Since $\alpha$ is proportional to $q$ uniformly for $q\ge2$, this proves the theorem. ∎

By [Mycielski's triangle-free examples, Theorem 14.12 in these notes](https://faculty.etsu.edu/gardnerr/5340/notes-Bondy-Murty-GT/Bondy-Murty-GT-14-3.pdf#page=2), the exponent can be arbitrarily large while no three vertices form a clique. Thus even knowing every complete-subgraph obstruction does not predict the order of growth.

### A gap at polynomial budgets

For an $s$-vertex graph take $q=16s^3$. If $G$ is three-colorable then $M_h(G)\le s^3 q^2$ by the upper bound. If it needs at least four colors then $M_h(G)\ge\alpha^3>q^3/8=2s^3 q^2$. Thus even distinguishing these separated cases is NP-hard by [graph three-colorability](https://doi.org/10.1016/0304-3975(76)90059-1). Here $h$ and both displayed budgets have polynomial unary lengths. This gap follows from the chromatic estimate alone.

## 7. Scope and neighboring work

The original Graviterra history notes proved the unweighted path law at $h=2$. They also gave the geometric upper bound for arbitrary $h$, a matching lower bound assuming constant positive gains on each leaf, and an asymptotic lower bound of exponential base three for $h=3$. The operation in Section 2 removes the restriction on positive gains. It uses arbitrary mixed subsets of the short lengths and keeps the charges from different pairs simultaneously valid.

The problem has neighbors in additive combinatorics. [Alon, Huang and Sudakov](https://www.tau.ac.il/~nogaa/PDFS/nonksum5.pdf#page=1) study how many subsets of a fixed cardinality are nonnegative for a single list of numbers. The present threshold asks when some short subset is strictly positive on two different lists. The local path recursion also appears, with reversed directions, in [Wigderson and Yehudayoff, p. 35](https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonYe_ML2016.pdf#page=7) in the context of error growth. Their measure takes the maximum at one vertex. Here we count all starting vertices, and the lower bound on every score design comes from the short-word prohibitions.

These are written proofs. No formal verification, external expert review or claim of publication priority is implied.
