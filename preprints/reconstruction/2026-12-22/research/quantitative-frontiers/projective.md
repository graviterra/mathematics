# When the largest hidden margin forces projective geometry

**Graviterra** · Quantitative convex geometry

At sufficiently large loss a score comparison with arbitrary real entries forces a covering problem with binary incidence vectors. The covering reduction holds at finite sizes. On a distinguished family of budgets and row counts, an optimal score table recovers the points and hyperplanes of a finite projective space.

## 1. A covering criterion for real scores

There are $d$ probes and at most $m$ rivals. Each rival-minus-root score row $v_i\in\mathbb R^d$ has range at most one. On a word of frequency $z$ the root's margin per copy is $g(z)=-\max_i v_i\cdot z$. Let $\gamma_\infty$ maximize $g$ on the probability simplex, $\gamma_N$ on the frequencies of words of lengths $1,\ldots,N$ and $\gamma_{=N}$ on the frequencies at exactly $N$. We measure the loss $\gamma_\infty-\gamma_N$, or the potentially larger exact-length loss $\gamma_\infty-\gamma_{=N}$.

A **weighted $N$-cover** consists of a probability vector $w$ on at most $d$ points and at most $m$ blocks $S_i$ of points. Every list of $N$ points, repetitions permitted, must lie in one common block. The load is $\max_i w(S_i)$. Points of weight zero may be removed. The minimum load is denoted by $A_N(d,m)$. It is attained, with rational weights, by linear programming over finitely many incidence patterns.

**Theorem 1.** Fix $0<\delta\le1$ with $\delta\ge1-1/N$. The following are equivalent.

1. A score table has exact-length loss at least $\delta$.
2. A weighted $N$-cover has load at most $1-\delta$.
3. A score table with at most three levels on each probe has cumulative loss at least $\delta$. At $N$ its only nontrivial implication has the entire rival set as premise and the root as conclusion. At $N+1$ every label is exposed.

These are existence statements with the same bounds on the number of probes and rivals. Whenever $A_N(d,m)\le1/N$ the largest loss is exactly
$$
                         \boxed{\,1-A_N(d,m)\,}.
 \tag{1}
$$
This includes both the cumulative and exact-length problems. Here and below the trivial case $A_N=1$ gives zero in (1) if $N=1$ and $d=1$ or $m=1$.

**Proof.** Choose an optimal continuous frequency $w$ and restrict attention to probes with positive weight. Write $b_i=v_i-\min_j v_{ij}\mathbf1$ using the original rows, so $0\le b_{ij}\le1$. Put
$$
 \alpha=1-\delta,\qquad u_i=b_i\cdot w,\qquad
 s_i=-\gamma_\infty-v_i\cdot w\ge0.
$$
Every supported word of length $N$ has some blocking row with
$$
 \frac1N\sum_{\text{slots }j} b_{ij}\ \ge\ 1-\alpha+u_i+s_i.
 \tag{2}
$$
Let $S_i$ be the union of all supports of such words for row $i$. For nonempty $S_i$, necessarily $u_i+s_i\le\alpha$, and each $j\in S_i$ satisfies
$$
 b_{ij}\ge1-N\alpha+N(u_i+s_i).
$$
The other $N-1$ slots contribute at most $N-1$. Also $u_i>0$, since (2) requires at least one positive entry on the support of $w$. Consequently
$$
 w(S_i)\le \frac{u_i}{1-N\alpha+N(u_i+s_i)}
        \le \frac{u_i}{1-N\alpha+Nu_i}\le \alpha .
 \tag{3}
$$
The final inequality uses $1-N\alpha\ge0$ and $u_i\le\alpha$. This gives the cover. At $\alpha<1/N$, equality $w(S_i)=\alpha$ forces $u_i=\alpha$, $s_i=0$, and on the supported probes $b_i=\mathbf1_{S_i}$.

Conversely take a weighted cover and delete redundant blocks until every remaining block $S_i$ has a private list of $N$ points contained in no other block. Use zero root and rows
$$
 v_i=\mathbf1_{S_i}-(1-\epsilon)\mathbf1,\qquad
 0<\epsilon<1/(N+1).
 \tag{4}
$$
Every word through $N$ lies in a block, by repetition of its slots, giving margin $-\epsilon$. The continuous margin is at least $1-\alpha-\epsilon$ by $w$. On the private list of $S_i$ the chosen rival scores $\epsilon$ and every other rival scores strictly below zero. Append a point outside $S_i$, which exists because its load is below one. Now every block misses at least one slot, so the root wins strictly. Thus each rival can be exposed, and the root first wins against them all at $N+1$. This proves the required closure statements because each proper subset misses some privately exposed rival. Duplicate probes if necessary to realize exactly $d$. Rational $\epsilon$ gives rational scores. Finally the cumulative loss cannot exceed the exact-length loss. ∎

The reduction from covers to score tables works at every positive loss. In the other direction (3) uses the high-loss hypothesis essentially. For example with two probes and two copies there is no cover by proper blocks, whereas a positive score loss is possible.

## 2. Counting blocks by successively fixing points

For a cover of load at most $\alpha<1$ let $r(U)$ count the blocks containing every point of $U$, allowing repeated blocks. If $U$ is a list of length $j$, then
$$
 \alpha\,r(U)\ \ge\ \sum_{i:U\subseteq S_i}w(S_i)
                  =\sum_z w_z\,r(U,z).
 \tag{5}
$$
Starting with $r(U)\ge1$ for $j=N$, apply (5) successively down to the empty list. Set $c_0=1$ and
$$
 c_{j+1}=\lceil c_j/\alpha\rceil.
$$
Then $r(U)\ge c_{N-j}$ for every list of length $j\le N$ and $m\ge c_N$. This is the weighted counterpart of the classical recursive bound for covers.

Let $q\ge2$ be an integer. Write $P_j=1+q+\cdots+q^j$ for $j\ge0$ and $P_{-1}=0$. At $\alpha=P_{N-1}/P_N$ we have $\alpha^{-1}=q+1/P_{N-1}$, so $c_j=P_j$ up to $j=N$. At a strictly smaller load the final bound becomes at least $P_N+1$.

## 3. Projective equality is forced

**Theorem 2.** Let $N\ge2$ and $q\ge N$ be integers, and allow at most $m=P_N$ rivals. For any number $d$ of probes the loss, even at exact length, satisfies
$$
       \gamma_\infty-\gamma_{=N}\ \le\
               1-\frac{P_{N-1}}{P_N}=\frac{q^N}{P_N}.
 \tag{6}
$$
Equality is possible exactly when $d\ge P_N$ and a projective space of dimension $N$ and order $q$ exists. Every prime power $q$ works. In dimension two the existence condition allows arbitrary projective planes. For $N\ge3$ it requires a prime power.

At equality, after selecting $P_N$ probes, the rows are precisely the point-hyperplane incidence rows of such a space, up to a common additive constant in the difference scores. If $d=P_N$ the continuous optimum is uniquely uniform. For larger $d$, every other probe receiving positive mass at any optimum duplicates one selected column, with total mass $1/P_N$ per class. Extra unused probes are addressed below.

**Existence and upper bound.** The load $\alpha=P_{N-1}/P_N$ is strictly less than $1/N$ since $q\ge N$. The upper bound follows from Theorem 1 and Section 2. On the $P_N$ points of a projective space take the $P_N$ hyperplanes as blocks with uniform weights. Each has $P_{N-1}$ points. Every $N$ points lie in some hyperplane, and each hyperplane has a private spanning list of $N$ points. This is the desired cover. For prime power $q$ take the one-dimensional subspaces in $\mathbb F_q^{N+1}$ as points and the kernels of nonzero linear functionals as hyperplanes. Scalar multiples define the same point or the same hyperplane. Formula (4) gives the stronger closure transition at equality.

**Necessity.** Choose a continuous optimum $w$ with support size at most $m$. Indeed the linear program maximizing $g$ has a vertex on its optimal face. With $s$ positive weights, normalization leaves $s$ variables including the margin, hence $s$ independent tight rival inequalities are necessary. This uses the original $m$-row bound.

Apply Theorem 1 to that support, and abbreviate
$$
        v=P_N,\qquad B=P_{N-1},\qquad C=P_{N-2}.
$$
Each point belongs to at least $B$ blocks and each pair of distinct points to at least $C$ blocks. The weighted mean of the degrees is at most $v\alpha=B$ by (5). Thus there are exactly $v$ rows, all blocks have mass $\alpha$, every supported point has degree $B$, and (3) forces binary incidence on this support. All rows are tight at $w$, giving the common additive constant since their centered means are all $\alpha$.

Fix a supported point $j$. Counting weights within the $B$ blocks through $j$ gives
$$
 B\alpha \ \ge\ B w_j+C(1-w_j),\qquad
 w_j\le\frac{B^2/v-C}{B-C}=\frac1v.
$$
The identity uses $B^2-vC=B-C=q^{N-1}$. Since the support size is at most $v$, all weights equal $1/v$ and there are $v$ probes on this support. Equality forces **every** distinct pair to have exactly $C$ common blocks. The square incidence matrix $D$, rows indexed by blocks and columns by points, now satisfies
$$
  D^\mathsf{T} D=(B-C)I+C\mathbf1\mathbf1^\mathsf{T}.
$$
It is invertible and has row and column sums $B$. It commutes with the displayed matrix, so $DD^\mathsf{T}=D^\mathsf{T}D$. This is a symmetric $2$-design. At $N=2$ any two points lie on one line and any two lines meet at one point, giving a projective plane of order $q$.

**Why higher dimension forces projective space.** For $N\ge3$ set $E=P_{N-3}$. Fix two points. For each point $z$ count the $c_z$ common blocks of the pair that also contain $z$. We have
$$
 E\le c_z\le C,\qquad
 \sum_z c_z=CB,\qquad
 \sum_z c_z^2=CB+C(C-1)C.
$$
The lower bound is (5) applied to triples. The last identity uses intersection size $C$ for distinct blocks. Substituting $v=qB+1$, $B=qC+1$, $C=qE+1$ now gives
$$
 \sum_z(c_z-E)(C-c_z)=0.
$$
Every term is nonnegative. Thus each $c_z$ is $E$ or $C$, and exactly
$$
 \frac{CB-vE}{C-E}=q+1=\frac{v-C}{B-C}
$$
points lie in all common blocks. In particular the line generated by any two points has this size.

The [Dembowski–Wagner theorem as stated by Kantor, p. 239](https://pages.uoregon.edu/kantor/PAPERS/DembWag.pdf#page=1) now identifies the symmetric design with the points and hyperplanes of a projective space. Its line and point counts determine the order and dimension. For dimension at least three the classical coordinatization theorem and the finite division ring theorem identify it with the space over a finite field.

**Extra probes and the exact converse.** On arbitrary probes the normalized entries still lie in $[0,1]$ with the same additive constant in every row. Since every row has mean $\alpha$ on the selected support, any blocking at length $N$ requires an average of one in the normalized entries. Thus every $N$ probes, repetitions allowed, have a common row in which all entries are one. Conversely this condition together with a projective submatrix suffices.

To check the converse, use uniform weights on the selected probes and weight zero on the others. Count memberships using only entries equal to one. Equation (5) still applies to every list, even one involving zero-weight probes. Each probe therefore has at least $B$ ones, and every pair at least $C$ common ones. Averaging over the rows shows that every frequency has some normalized score at least $\alpha$. Uniform weights on the selected probes attain exactly $\alpha$. Every word through $N$ has normalized maximum one. This proves (6) with equality for both losses.

For a probe to have positive mass at any optimum, row averaging forces it to have exactly $B$ ones and all remaining entries zero. Call this column $a$. Put $z=D^\mathsf{T}a-C\mathbf1\ge0$. Using the two design identities,
$$
 \mathbf1^\mathsf{T}z=B-C,\qquad
 \|z\|^2=(B-C)^2.
$$
Thus $z$ has only one nonzero entry and $a$ coincides with the corresponding column of $D$, by invertibility. On the resulting projection to the $v$ classes all row scores must equal $\alpha$. Invertibility again forces the class masses to be uniform. This proves the full assertion. ∎

## 4. Finite separation and stability

**Theorem 3.** Keep the notation of Theorem 2. Suppose the exact-length loss is at least
$$
 1-\alpha-\eta,\qquad
 \alpha=B/v,\qquad 0\le\eta<1/(3v^2).
$$
Then $d\ge v$ and the covering pattern from (2) on some optimal support is already the incidence matrix of a projective space of dimension $N$ and order $q$. In particular, if no such projective space exists or fewer than $v$ probes are available, the loss is bounded above by
$$
             1-\frac Bv-\frac{1}{3v^2}.
$$

There is also a bound on the actual entries. Put $\alpha'=\alpha+\eta$. With the initial normalization in Theorem 1, on the selected support
$$
 \begin{array}{ll}
 b_{ij}\ge1-\dfrac{Nv\eta}{1-N\alpha'} & (j\in S_i),\\[4pt]
 b_{ij}\le3v^2\eta & (j\notin S_i).
 \end{array}
 \tag{7}
$$
The first estimate becomes informative for sufficiently small $\eta$.

**Proof.** Choose a continuous optimum with at most $v$ positive weights. As $1/q-\alpha=1/(qv)$, we have $\alpha'<1/q\le1/N$. Theorem 1 applies and (5) gives exactly the same integer lower bounds as before. Indeed $P_{j-1}/\alpha'>qP_{j-1}=P_j-1$. In particular there are $v$ blocks and each supported probe has degree at least $B$. The total weight on probes of degree larger than $B$ is at most $v\eta$ by the weighted mean degree bound. Each probe of degree $B$ satisfies
$$
       w_j\le\frac{B\alpha'-C}{B-C}
          =\frac1v+\frac{B}{B-C}\eta\le\frac1v+2\eta.
$$
If fewer than $v$ supported probes had degree exactly $B$, the total mass would be at most
$(v-1)(1/v+2\eta)+v\eta<1$. Hence there are $v$ supported probes and every degree is $B$.

A block with $B+1$ or more probes would have mass at least
$1-(v-B-1)(1/v+2\eta)>\alpha'$. Thus every block has at most $B$ points. The degree sum forces equality throughout. Counting distinct ordered pairs within the blocks now forces every pair to have exactly $C$ common blocks, since $B(B-1)=(v-1)C$ and each pair already has at least $C$. The triple bound from (5) is unchanged. The design argument of Section 3 applies.

Finally let $\epsilon_i=\alpha'-w(S_i)$. The deficiencies are nonnegative and sum to $v\eta$. With $\Delta_i=\alpha'-u_i$ the proof of (3) gives
$$
 (1-Nw(S_i))\Delta_i+Nw(S_i)s_i\le\epsilon_i.
$$
Thus $\Delta_i\le v\eta/(1-N\alpha')$. On the block, $b_{ij}\ge1-N\Delta_i$ by (2). Off the block, the total weighted contribution is at most $\epsilon_i$ by subtracting the mandatory within-block contribution from $u_i$. Every weight is at least $1/v-2(v-1)\eta>1/(3v)$. These estimates give (7). ∎

As a small example $N=3$, $q=3$ gives $v=40$ and $B=13$. With 40 rivals and at least 40 probes the exact loss is $27/40$. Even a loss strictly greater than $27/40-1/4800$ forces the point-hyperplane pattern on 40 probes. The theorem gives a sufficient tolerance with no claim that it is optimal.

## 5. Two copies and earlier covering theory

At $N=2$, $A_2(d,m)$ is exactly the **all-to-all comparison data limit** restricted to at most $d$ points. Every pair of data items must share a machine and one minimizes the largest weighted load. For $d\ge m$ this point restriction disappears by [Hall, Horsley and Stinson, Lemma 3.3](https://arxiv.org/pdf/2309.00213#page=4). Equivalently the inverse load is the largest fractional matching size of an intersecting hypergraph on $m$ vertices. The same support reduction works at general $N$ by minimizing the maximum load with $m$ linear inequalities. A basic optimum has at most $m$ positive weights.

For $d\ge4$ and $m\ge6$, six pairs of a four-point set with uniform weights show $A_2(d,m)\le1/2$. Theorem 1 therefore applies. The [small-count theorem](small-margins.md) gives the remaining cases. For **every** $d,m\ge3$ the largest two-copy loss is
$$
                       1-A_2(d,m).
$$
Indeed for $d=3$ use all three pairs and weights $1/3$. For $m=3$ use the same example. For $m=4,d\ge4$ use weights $(2,1,1,1)/5$ with the three pairs through the heavy point and the triple avoiding it. For $m=5,d\ge5$ the triple-and-pair example in the small-count theorem has weights $(3,1,1,2,2)/9$ and load $5/9$. In each case the matching score upper bound forces the load lower bound by (4). For $d<3$ or $m<3$ the cover formula can fail at positive losses below the threshold.

As examples, use [the table after Lemma 3.4 in Hall, Horsley and Stinson](https://arxiv.org/pdf/2309.00213#page=5) for $d\ge m$.

| Rivals $m$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Largest loss | $1/3$ | $2/5$ | $4/9$ | $1/2$ | $4/7$ | $7/12$ | $3/5$ | $5/8$ | $9/14$ | $2/3$ | $9/13$ |

The table uses known covering values. The transfer to unrestricted real rows and a single disappearing implication is the issue treated here.

## 6. Scope and literature

The nested ceilings and the projective examples have classical antecedents. Compare [Gordon, Kuperberg and Patashnik, Theorem 1](https://arxiv.org/pdf/math/9502238#page=1) on the Schönheim bound and [their projective constructions](https://arxiv.org/pdf/math/9502238#page=2). For two copies the projective optimum and the connection of equality with projective planes already appear in [Hall, Horsley and Stinson, Theorem 1.2](https://arxiv.org/pdf/2309.00213#page=2). The higher-dimensional identification in Section 3 invokes Dembowski–Wagner and [the standard classification of finite projective spaces, summarized here](https://cage.ugent.be/~jmdhaese/Finale%20versie%20thesis%20Jozefien%20Dhaeseleer.pdf#page=13).

The weighted design problem can also be viewed as a limit of ordinary covers. Choose rational optimal weights and replace each point by a class of copies proportional to its weight, each block by the union of its classes. One obtains a uniform population in which every $N$-set is covered. Enlarge the blocks up to their maximum size if desired. The inverse operation before enlargement compresses classes with identical incidences. This explains why several design-theory ingredients of the proof should be expected. It does not implement the passage from a real score table to those blocks, or describe the threshold scores at equality.

The results above are written proofs. They assert no separate Lean verification or publication priority. The score regime below $1-1/N$ and the best general tolerance in Section 4 remain open here.
