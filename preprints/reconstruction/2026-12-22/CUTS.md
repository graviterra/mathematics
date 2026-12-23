# A cut test for integer delay with unequal gains

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 5](delay/article.pdf) · [Integer delay](DELAY.md) · [Proof sources](palomar/delay.md)

The [cut calculations](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-forest/Challenge.lean) describe necessary conditions on a hypothetical minimal counterexample. The [general subset theorem](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/Challenge.lean) now proves the prefix bound on all finite graphs. The separate [integer-delay paper](https://hexagonmath.org/2612.06621v1) proves the unrestricted equality $M=P$.

A cut can turn a cyclic instance into two forest problems even when losses run in both directions across the cut. The key is to compare the demand passed to the second part with the gains needed to pay its losses from the first part. We can also average several cuts when no single one pays every demand.

## The prefix assertion

Use the legality conditions of Paper 5. Let $V$ be the vertex set, $q_{ij}$ the nonnegative integer edge weights, $r_i$ the nonnegative integer thresholds and $b_i=1+r_i$. Fix a word strictly beating the thresholds. A hit of $i$ is a position positive on row $i$. Write $N_i$ for the number of its hits. For an order $f$, write

$$
x_i(f;b)=b_i+\sum_{k<_f i}q_{ik}x_k(f;b).
$$

Delete positions positive nowhere. We may erase losses at nonneighbors of the hit vertex. To check this, consider a tested positive edge and drop every position hitting neither endpoint. These positions can only hurt the two scores. On the remaining positions the two entries are unchanged, so any forbidden win would have been possible originally. Zero-weight pairs only require the singleton prohibition. These operations preserve strict wins.

List the positive gains at $i$ as $g_{i1}\ge\cdots\ge g_{iN_i}>0$, with ties resolved once. Put $G_i(k)=\sum_{\ell=1}^k g_{i\ell}$, including $G_i(0)=0$. Let $L_i(U)$ be the total loss at $i$ from all hits of its neighbors in $U$. Define

$$
F_i(U)=\min\{k:G_i(k)>r_i+L_i(U)\},\qquad t_i=F_i(V).
$$

These functions are monotone and $b_i\le F_i(U)\le t_i\le N_i$.

**Prefix assertion.** There is a distribution on orders with $\mathbb E x_i(f;b)\le t_i$ for every $i$.

Universally, this assertion is equivalent to the unrestricted delay equality. One direction follows by summing against nonnegative prices and using the dichotomy of Paper 5. Conversely, assume its universal priced bound. Keep just the first $t_i$ hits on each row. Losses can only decrease, so this shorter word is legal and still beats all thresholds. Apply the priced bound to this word for every nonnegative integer price vector. If $t$ lay outside the convex hull of the order vectors plus the nonnegative orthant, strict separation would give a nonnegative price vector charging every order strictly more than $t$. As there are finitely many orders we can approximate the prices by nonnegative rationals and clear denominators, a contradiction. This argument uses the priced assertion on the shorter word.

## Cutting the graph

Fix a nonempty proper subset $S$ and put $T=V\setminus S$, $H_i=F_i(S)$ for every vertex. For $j\in T$ set

$$
d_j=b_j+\sum_{i\in S}q_{ij}H_i,\qquad
\lambda_S=\max_{j\in T}\frac{d_j}{H_j}.
$$

**Cut lemma.** Suppose the prefix assertion holds for the two smaller instances constructed below. Then a distribution on orders of $V$ has mean bounded coordinatewise by

$$
B^S_i=\begin{cases}
H_i & i\in S,\\
\lambda_S t_i & i\in T.
\end{cases}
$$

In particular, $\lambda_S\le1$ suffices. The hypothesis on the two smaller instances holds if both induced positive-edge graphs are forests, by Theorem 17 of Paper 5. It also holds for every cut in a putative counterexample to the prefix assertion with the fewest vertices.

**Proof.** On $S$ keep the first $H_i$ hits of each vertex and the original thresholds. This word wins by the definition of $H_i$, since trimming the other rows cannot increase the loss. Obtain an order distribution with means $\mu_i\le H_i$.

On $T$ keep the first $t_j$ hits of each vertex. At row $j$ abbreviate $h=H_j$ and divide the row by $g_{jh}$, capping the resulting positive entries at one. Give it threshold $h-1$. Scaling and capping preserve every pair prohibition, as a new positive score implies an old positive score. The first $h-1$ gains now contribute $h-1$. The remaining gains are uncapped after division. Since

$$
G_j(t_j)>r_j+L_j(S)+L_j(T),\qquad
G_j(h-1)\le r_j+L_j(S),
$$

their original sum exceeds $L_j(T)$, enough to beat the new threshold. Thus the second instance has an order distribution whose expected counts at demands $H|_T$ are at most $t|_T$.

Sample the two orders independently and place $S$ first. At any fixed second order $g$, the counts in $T$ are a linear map $A_g$ of its input demands, with nonnegative coefficients by the recursion. The input is random, with mean $b_j+\sum_{i\in S}q_{ij}\mu_i\le d_j\le\lambda_S H_j$. Independence therefore bounds the expected count vector on $T$ by $\lambda_S\mathbb E[A_g H|_T]\le\lambda_S t|_T$. This proves the lemma. The same proof permits replacing the $H_i$ for $i\in S$ in $B^S$ and $d$ by any achieved means $\mu_i$. ∎

## A necessary condition on every cut at once

**Corollary.** In a counterexample to the prefix assertion with the fewest vertices, there is one nonnegative integer price vector $c$ for which every nonempty proper $S$ satisfies

$$
\sum_{i\in S}c_i(t_i-H_i)
<
(\lambda_S-1)\sum_{j\notin S}c_j t_j .
$$

Indeed separate $t$ from the order hull plus the nonnegative orthant as above. Apply the same separating prices to the distribution obtained for each cut and rearrange $c\cdot t<c\cdot B^S$. In particular every $\lambda_S$ must exceed one. If some convex combination of the $B^S$ is at most $t$, mixing the corresponding order laws proves the prefix assertion.

**Why averaging helps.** Give a single edge weight three and use columns $(1,-6/5)$ and $(-1/2,1)$ with counts $(2,3)$ and thresholds zero. A strict pair win with counts $a,b$ requires $6a/5<b<2a$, impossible for $a+b\le4$. The displayed word wins with $t=(2,3)$. The cuts have factors $4/3$ and $2$, respectively. The two bounds $(1,4)$ and $(4,1)$ average to $(2,3)$ with weights $2/3$ and $1/3$. Neither cut alone would certify this budget. This illustrates the cut test on an already solved graph.

## A cyclic example with no integer split

Take the three rows $C,A,B$ and multiplicities in Proposition 14 of [Paper 5](delay/article.pdf). Join a fourth vertex $D$ to all three with unit weights. Give every old hit score $-1$ on $D$. Add eleven copies of a new column scoring one on $D$ and $-1/352$ on each old row. Scores in order $C,A,B,D$ are $(1/32,31/32,31/32,1)$. No old pair can benefit from the new column. A two-position word trying to win on $D$ and an old row needs one column of each kind, leaving zero on $D$. Hence the word is legal. Its positive-edge graph has triangles and its directed graph of losses is strongly connected.

Take $S=\{C,A,B\}$. Here $H=t=(4,4,2,11)$ and $d_D=1+4+4+2=11$. Both induced graphs are forests. Concretely place $C$ first among the old rows with probability $3/4$ and last with probability $1/4$, breaking the leaf tie arbitrarily. Place $D$ last. The expected counts are $(9/4,4,7/4,9)$, within budget. Yet any simultaneous integer split as in Proposition 14 would restrict to one on the original three rows. Removing charges to $D$ only decreases the positive denominators of the old floor inequalities. Proposition 14 rules this out.

## A stronger test for a fixed first block

Suppose a first-block distribution has means $\mu_i\le t_i$ and set

$$
h_j=\left\lceil b_j+\sum_{i\in S}q_{ij}\mu_i\right\rceil
\qquad(j\in T).
$$

Let $L'_j(u)$ be the loss on $j$ from just the first $u_k$ hits of each neighbor $k\in T$. Search for integers $h\le u\le t|_T$ with

$$
G_j(u_j)-G_j(h_j-1)>L'_j(u)\qquad(j\in T).
$$

When such $u$ exists, the same proof divides by $g_{j,h_j}$ and clips, now retaining $u_j$ hits. The second instance has demands $h$ and gives the required bound if the prefix assertion holds for it. The test includes the original successful cuts since $h\le H|_T$ then permits $u=t|_T$.

Start at $u=h$, rejecting if it exceeds the budget. Increment any violating coordinate until the inequalities hold or a budget would be exceeded. This finds the least feasible vector whenever one exists. Indeed if $u$ is below a feasible $v$ and $j$ violates the test, then $u_j<v_j$, since $L'_j$ is nondecreasing in the other coordinates. The invariant survives every step and the budgets bound the number of increments. Failure only rules out this particular prefix certificate.

For example, take the path $i,j,k$ with unit edges and zero thresholds. In row order $i,j,k$ use two copies of $(1,-9/20,0)$, one of $(-1,1,0)$, three of $(0,2/5,0)$ and one of $(0,-11/10,1)$. Every pair restriction holds. A high $j$ hit cancels the $i$ hit, an $i$ hit cancels a low $j$ hit and a $k$ hit cancels either $j$ hit. Totals are $(1,1/5,1)$ and $t=(2,4,1)$. For $S=\{i\}$ the first cut test gives $H_j=1<d_j=2$. The stronger test works with $h_j=2$ because the three low gains sum to $6/5>11/10$.

Theorem 18 of [Paper 5](delay/article.pdf) excludes any such counterexample. The examples here distinguish what the individual cut certificates can prove.
