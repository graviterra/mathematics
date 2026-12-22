# The complete six-probe margin table

**Graviterra** · Quantitative convex geometry

For $d=6$ probes let $G(6,m,N)$ be the maximum loss multiplied by the copy budget $N$ in the [small-count note](small-margins.md). The table below completes the computation for every number of rivals and every budget. One can realize every positive entry while a single implication at $N$ disappears at $N+1$.

| Rival limit $m$ | $N=2$ | Every $N\ge3$ |
|---|---:|---:|
| 1 | $0$ | $0$ |
| 2 | $1/2$ | $1/2$ |
| 3 | $2/3$ | $2/3$ |
| 4 | $4/5$ | $4/5$ |
| 5 | $8/9$ | $8/9$ |
| 6 | $1$ | $1$ |
| 7 | $16/15$ | $14/13$ |
| 8 | $12/11$ | $12/11$ |
| 9 | $8/7$ | $15/13$ |
| 10 | $6/5$ | $6/5$ |
| 11 | $6/5$ | $11/9$ |
| 12 or 13 | $6/5$ | $16/13$ |
| 14 | $6/5$ | $9/7$ |
| 15 to 19 | $4/3$ | $4/3$ |
| 20 or more | $4/3$ | $3/2$ |

The loss per copy is the displayed entry divided by $N$. Only two kinds of rounding, pairs and triples, compete in the new range. At 15 to 19 rivals the pairs beat the triples even when all budgets are large. The optimal value at one copy is $1-1/\min(6,m)$.

This is a finite proof with an enumerative step. The 66 and 462 cases in Section 4 were checked by integer set recursion. The displayed rational certificates supply all continuous inequalities. No numerical optimization is assumed in the proof.

## 1. The reduction

Use the [rounding and intersection arguments](small-margins.md) there. Take an optimal frequency $w$ and write
$$
  Nw=f+r,\quad f\text{ integral},\quad 0\le r_i<1,\qquad
  \sum r_i=t\in\{0,\ldots,\min(5,N)\}.
$$
We label the six coordinates $0,1,2,3,4,5$. For positive loss $L/N$ at exact length $N$, every $t$-set $T$ must be covered by a row $b\in[0,1]^6$ with $b(T)-b\cdot r\ge L$. Singletons and their complements permit only $L\le5/6$. Replace $r,b,T$ by $\mathbf1-r,\mathbf1-b,T^c$ if $t>3$. The new $t$ is two or three for any case of interest. We need only investigate $L>1$. The proof allows zero and unit remainders.

## 2. Pairs

Sort $r_0\le r_1\le\cdots\le r_5$ in this section. When $t=2$, the argument at the start of Section 4 of the small-count note shows that the union of pairs covered by a row has mass at most $2-L<1$. Each pair has mass at most $2-L$, so a four-set cannot have mass below one. Thus each row covers at most an individual pair or the three pairs within a triple of mass at most $2-L$. The available triples form a down-set $J$ under coordinatewise comparison of their increasing index lists.

Here and below index strings such as $025$ denote sets. Section 4 gives the finite check that, if the pairs can be covered in $m$ rows, one of the following lists at that $m$ is contained in $J$. At intermediate $m$ use the next larger listed value. The last column bounds $2-L$ from below.

| $m$ | Triples required | Coefficients, including final pair $45$ | Bound |
|---:|---|---|---:|
| 7 | $025,034,124$ | $4,3,5,3$ | $14/15$ |
| 8 | $015,034,123$ | $2,3,3,3$ | $10/11$ |
| 9 | $015,123$ | $2,4,3$ | $8/9$ |
| 9 | $034,123$ | $0,4,3$ | $6/7$ |
| 14 | $012$ | $2,3$ | $4/5$ |
| 15 or more | none | $3$ | $2/3$ |

To verify a bound $b$, append the pair $45$ to the triples, form the indicated combination of their incidence vectors and divide by the coefficient sum. The resulting vector $a$ has
$$
   \sum_{i=j}^5 a_i\ \ge\ (6-j)b/2\qquad(0\le j\le5).
$$
Since $r$ is nonnegative and increasing this gives $a\cdot r\ge (b/2)\sum r_i=b$. But every constituent has mass at most $2-L$. This proves the stated inequalities. In the two alternatives at $m=9$ the weaker has $b=6/7$.

## 3. Triples

Now sort $r_0\ge\cdots\ge r_5$. Write $a=L-1>0$ and $z_i=(r_i-1/2)/a$, so $\sum z_i=0$. The largest triple has mass at most $3-L$, hence
$$
   C=z_0+z_1+z_2\le\frac{1}{2a}-1 .
 \tag{1}
$$
The [six-coordinate argument](small-margins.md#4-six-rivals-in-any-dimension) shows that a row covering multiple triples can be counted as one of two families:

* all triples disjoint from a pair $ij$ with $r_i+r_j\ge L$, equivalently $z_i+z_j\ge1$,
* all triples containing a pair $ij$ with $r_i+r_j\le2-L$, equivalently $z_i+z_j\le-1$.

Indeed for a star sharing pair $P$ and using third points $U$, the upper bound is $\max(2-r(P),3-r(P\cup U))$. The second term can exceed one only with exactly two choices of third point, giving the first family above. Complementation gives the other case. Any individual triple may also be covered separately.

Let $H$ be the down-set of pairs satisfying the positive inequality. Let $J$ be the down-set obtained by reflecting the negative pairs by $i\mapsto5-i$. We may interchange $H,J$ by replacing $z_i$ with $-z_{5-i}$ and complementing the triples. This preserves $C$. Section 4 verifies that for each indicated rival limit one of the following requirements, up to interchange, is necessary. Each requirement means that the listed pairs belong to the indicated sets. A dash denotes the empty requirement.

| $m$ | $H$ | $J$ | Multipliers in that order | Lower bound for $C$ |
|---:|---|---|---|---:|
| 7 | $14,23$ | $13$ | $2,3/2,2$ | $11/2$ |
| 7 | $15,23$ | $03$ | $2,1,0$ | impossible |
| 7 | $05,34$ | — | $1,2$ | impossible |
| 8 | $05,14$ | $04$ | $3/2,5/2,1$ | $5$ |
| 8 | $04,23$ | $05,13$ | $1,1/2,1,2$ | $9/2$ |
| 8 | $05,23$ | — | $2,5/2$ | $9/2$ |
| 8 | $14,23$ | $12$ | $2,1,3/2$ | $9/2$ |
| 9 | $05,12$ | $04$ | $1,3/2,1$ | $7/2$ |
| 9 | $14$ | $12$ | $2,1/2$ | $5/2$ |
| 9 | $15$ | $01$ | $3,0$ | $3$ |
| 9 | $23$ | $12$ | $3/4,3/2$ | $9/4$ |
| 9 | $05,23$ | — | $2,5/2$ | $9/2$ |
| 10 | $05,12$ | $03$ | $3/2,3/2,0$ | $3$ |
| 10 | $13$ | $12$ | $1,1$ | $2$ |
| 10 | $05,13$ | — | $1,2$ | $3$ |
| 10 | $23$ | — | $3/2$ | $3/2$ |
| 11 | $05$ | $03$ | $1/4,1$ | $5/4$ |
| 11 | $04,12$ | $12$ | $1,1,1/2$ | $5/2$ |
| 11 | $05,12$ | — | $3/2,3/2$ | $3$ |
| 11 | $13$ | — | $3/2$ | $3/2$ |
| 13 | $05$ | $01$ | $1/3,5/6$ | $7/6$ |
| 13 | $12$ | — | $3/2$ | $3/2$ |
| 19 | $01$ | — | $3/4$ | $3/4$ |

Here is how to check every multiplier. Use nonnegative gaps $g_j=z_{j-1}-z_j$ for $1\le j\le5$. In these coordinates
$$
 C=\frac12\sum_{j=1}^5\min(j,6-j)g_j,\qquad
 z_i+z_l=\sum_{j=1}^5
     \left(\mathbf1_{\{i<j\}}+\mathbf1_{\{l<j\}}-\frac j3\right)g_j.
$$
For a pair in $H$ use the second linear form. For a pair in $J$ reverse its five coefficients. Every listed form must be at least one. The stated combination has each coefficient at most that of $C$, or at most zero for the impossible cases. Its multiplier sum therefore gives the claimed bound, or a contradiction. For instance, the first row uses twice $z_1+z_4$, three halves of $z_2+z_3$, and twice $-z_4-z_2$. Applying (1) gives $L\le14/13$ for seven rows. With twenty or more rows the ordinary rounding bound gives $3/2$.

## 4. Finite verification of the necessary requirements

The following recurrence specifies the whole discrete check. Let $P$ be the fifteen pairs and $T$ the twenty triples. Enumerate the down-sets of either list as follows.

1. Start with a list containing the empty family.
2. Process index strings of the chosen size in lexicographic order. For each string $e$, retain all current families and append $A\cup\{e\}$ for each current family $A$ containing all strict coordinatewise predecessors of $e$.
3. This gives exactly the down-sets because all prerequisites of a string occur earlier. The counts are 32 down-sets of $P$ and 66 of $T$.

For a list $\mathcal B$ of allowed groups of requests and remaining request set $R$ define
$$
 F(\varnothing)=0,\qquad
 F(R)=1+\min_{B\in\mathcal B,\ e\in B} F(R\setminus B),
       \quad e=\min R.
$$
Include every singleton group in $\mathcal B$. This recurrence is exact since the first chosen group can be any one covering $e$. Results may be cached for each fixed $\mathcal B$.

**Pair check.** For each down-set $J$ of $T$, take $R=P$ and include the three pairs of each triple of $J$ as a group. For each row-count cutoff $m$ in Section 2, if $F(P)\le m$ require that some triple list in that section at $m$ is contained in $J$.

**Triple check.** For every ordered pair $H,J$ of down-sets of $P$ discard it if $H$ meets the reflection of $J$. This leaves 462 possibilities. Use $R=T$. For each $p\in H$ include the triples disjoint from $p$ as one group. For each $p\in J$ include the triples containing the reflection of $p$ as one group. For each cutoff $m$ in Section 3, if $F(T)\le m$ require that a listed pair of requirements at $m$ holds in $H,J$ or in $J,H$.

The numbers of cases by exact recurrence value are as follows. Every requirement check passed. The enumerations include down-sets unattainable by any ordered remainders, which explains some small counts.

| $F$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pairs | 7 | 22 | 7 | 10 | 11 | 4 | 3 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| Triples | 20 | 30 | 104 | 78 | 106 | 57 | 33 | 7 | 18 | 5 | 1 | 2 | 0 | 0 | 1 |

This completes the upper bounds. At $N=2$ only the pair calculation is needed. At $N\ge3$ use the larger of the pair and triple bounds.

## 5. Exact constructions

**Pairs.** For $m=7,8,9$ and $N=2$ take weights $w=r/2$ in the [weighted covering construction](projective.md#1-a-covering-criterion-for-real-scores). The following blocks cover every pair. The denominator $D$ is for the remainder list $r$. The load is half the largest remainder mass of a block.

| $m$ | $D$ | $Dr$ | Blocks | Load |
|---|---:|---|---|---:|
| 7 | 15 | $8,6,6,4,4,2$ | $01,02,035,045,125,134,234$ | $7/15$ |
| 8 | 11 | $6,4,4,4,2,2$ | $01,02,03,045,125,135,14,234$ | $5/11$ |
| 9 | 7 | $4,2,2,2,2,2$ | $01,02,03,04,05,125,135,145,234$ | $3/7$ |

For $10\le m\le14$ at $N=2$ take all pairs on five probes and duplicate a probe. For $m\ge15$ use all pairs on six probes whenever the pair bound is larger. These complete layers work at all $N\ge2$.

**Triples.** In the next table each symbol prescribes a subset $S$ and an integer $c$. A positive pair $+ij$ means $S=\{i,j\},c=2$. A negative pair $-ij$ means $S$ omits exactly $i,j$ and $c=3$. A triple means $S$ equals the triple and $c=3$. Let $b$ be the distinguished probe and $T_*$ the stated triple. With any $0<\epsilon<1/(N(N+1))$ take
$$
 Nw=(N-3)e_b+r,\qquad
 v_S=\mathbf1_S-\frac{c+(N-3)\mathbf1_{\{b\in S\}}}{N}\mathbf1
                   +\epsilon\mathbf1 .
$$

| $m$ | $D$ | $Dr$ | $b$ | $T_*$ | Rows |
|---|---:|---|---:|---|---|
| 7 | 13 | $11,8,6,6,4,4$ | 0 | $123$ | $012,013,+14,+15,+23,-13,-12$ |
| 8 | 11 | $9,6,6,4,4,4$ | 0 | $123$ | $012,013,+14,+15,+23,+24,+25,-12$ |
| 9 | 13 | $9,9,6,5,5,5$ | 0 | $123$ | $012,013,014,015,+23,+24,+25,-12,-02$ |
| 10 | 10 | $7,7,4,4,4,4$ | 0 | $123$ | $012,013,014,015,+23,+24,+25,+34,+35,+45$ |
| 11 | 9 | $6,5,5,5,5,1$ | 1 | $023$ | $012,013,014,123,023,024,034,+05,-03,-02,-01$ |
| 12 | 13 | $8,8,7,7,7,2$ | 2 | $013$ | $012,023,024,123,124,013,014,034,134,+05,+15,-01$ |
| 14 | 7 | $4,4,4,4,4,1$ | 0 | $123$ | $012,013,014,015,023,024,034,123,124,134,234,+25,+35,+45$ |

Here are the exact finite tests on each line. Together they verify **all** budgets $N\ge3$.

1. The remainders sum to three, and $c-r(S)\ge L$ for every row, where $L$ is the target in the first table. Thus $w$ gives margin at least $L/N-\epsilon$.
2. For each of the 32 subsets $U$ of probes other than $b$, some row either contains $b$ and all of $U$, or excludes $b$ and has $|S\cap U|\ge c$. Take $U$ as the ordinary support of any word through $N$. This row scores at least $\epsilon$.
3. Among the 20 triples, every row has a private triple $T$ with $|S\cap T|\ge c$ and no other row satisfying its own inequality. At the word $(N-3)e_b+\mathbf1_T$ it strictly beats the root and all other rows are below zero.
4. In every row $|S\cap T_*|\le c-\mathbf1_{\{b\in S\}}$. At $(N-2)e_b+\mathbf1_{T_*}$ of length $N+1$, a row excluding $b$ thus has mass at most $c/(N+1)<c/N$. A row containing $b$ misses at least $4-c$ slots, and $(4-c)/(N+1)>(3-c)/N$. Both inequalities leave room for the given $\epsilon$.

For 13 rivals use the 12-row construction. For 15 through 19 the complete pair layer on six probes is stronger. At 20 or more take the complete triple layer from the small-count note. This proves the table.

The combinatorial reductions and explicit score tables here are written arguments with finite enumeration, separate from the earlier Lean results. The method is specific to six coordinates. A larger problem can allow one row to cover groups outside the pair and triple patterns used here.
