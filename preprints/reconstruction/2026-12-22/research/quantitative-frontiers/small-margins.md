# Exact loss with few rivals or probes

**Graviterra** · Quantitative convex geometry

Let $d$ count the probes, $m$ bound the number of rivals, $N$ denote the copy budget. Each rival-minus-root score row has range at most one. On frequency $q$ the root has margin $-\max_i v_i\cdot q$ per copy. Let $G(d,m,N)$ be the maximum possible loss between its best real frequency and its best word through $N$ copies, multiplied by $N$.

**Theorem.** For one copy,
$$
 G(d,m,1)=1-\frac1{\min(d,m)}.
$$
For $N\ge2$ the following values hold. The table gives the loss in units of $1/N$. A dash is outside this theorem.

| Probes | 1 rival | 2 | 3 | 4 | 5 | 6 | 7 to 9 | 10 or more |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $1$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $2$ | $0$ | $1/2$ | $1/2$ | $1/2$ | $1/2$ | $1/2$ | $1/2$ | $1/2$ |
| $3$ | $0$ | $1/2$ | $2/3$ | $2/3$ | $2/3$ | $2/3$ | $2/3$ | $2/3$ |
| $4$ | $0$ | $1/2$ | $2/3$ | $4/5$ | $4/5$ | $1$ | $1$ | $1$ |
| $5$ | $0$ | $1/2$ | $2/3$ | $4/5$ | $8/9$ | $1$ | $1$ | $6/5$ |
| $6$ or more | $0$ | $1/2$ | $2/3$ | $4/5$ | $8/9$ | $1$ | — | — |

The same values hold for loss computed at exactly length $N$. Every positive value is achievable with all shorter words present, each rival winning privately through $N$, only the full set of rivals generating the root at $N$, and every label exposed at $N+1$. The [weighted covering theorem](projective.md) gives further exact values when $N=2$ and in a high-loss regime for every $N$.

## 1. Reduction to pairs

An optimal continuous frequency $w$ can be chosen on at most $a=\min(d,m)$ probes. A vertex on the optimal face of the linear program maximizing the margin needs at least one tight row per positive coordinate, since normalization leaves that many independent variables including the margin. Restrict to its support of size $s\le a$.

Write $Nw=h+r$ with $h$ integral, $0\le r_j<1$, and $t=\sum_jr_j$ an integer. At every length-$N$ word $h+\mathbf1_T$ with $|T|=t$ some row, shifted by its own minimum to lie in $[0,1]^s$, satisfies
$$
                        b(T)-b\cdot r\ \ge\ L
 \tag{1}
$$
if the exact-length loss is at least $L/N$. The shift cancels since the totals agree. Rounding up the $t$ largest remainders bounds $L$ above by $t(1-t/s)$. This proves the claimed upper bounds at $N=1$ and for $a\le3$. For $s=4$ or $5$, the only remaining case has $t=2$ or $t=s-2$. In the latter case replace $T$ by its complement, $b$ by $\mathbf1-b$ and $r$ by $\mathbf1-r$. The difference in (1) is unchanged. Hence we may assume
$$
 0\le r_j\le1,\qquad \sum r_j=2,\qquad
            r_i+r_j\le2-L\quad(i\ne j).
 \tag{2}
$$
The last inequality follows by maximizing (1) separately on each pair.

A row covers a pair if (1) holds. Two elementary bounds will be useful.

* If it covers a star with center $i$ and nonempty leaf set $U$, then
  $$
      L\le (1-r_i)+(1-r(U))_+
       =\max(1-r_i,\ 2-r_i-r(U)).
       \tag{3}
  $$
  Indeed take the minimum leaf score $c$. The smallest covered score excess is at most $(1-r_i)b_i+c(1-r(U))$.
* If it covers disjoint pairs, averaging their inequalities gives
  $$
     L\le\sum_{i\text{ in the four endpoints}}(1/2-r_i)_+.
     \tag{4}
  $$

## 2. Four coordinates

Assume $s=4$ and $L>4/5$. Every pair has mass below $6/5$. The two largest coordinates outside the smallest have sum at least two thirds of the mass outside that smallest coordinate, so the smallest exceeds $1/5$. Applying the same argument to the complementary remainders gives largest coordinate below $4/5$. Thus (3) excludes covering two pairs with a common endpoint.

In (4), if at most two entries are below $1/2$ the sum is below $3/5$. For three entries below $1/2$ the sum is the remaining entry minus $1/2$, also below $3/5$. The other possibility with all four below $1/2$ contradicts their total. Thus six separate rows would be needed. This proves the upper bound for at most five rivals. With six or more the general bound gives $1$.

## 3. Five coordinates

Assume $s=5$ and $L>8/9$. Order the remainders increasingly as $r_1,\ldots,r_5$. Then
$$
 r_4+r_5<10/9,\qquad r_1+r_2>1/3,\qquad r_5<22/27 .
$$
The second follows because the largest three sum to at most $3(r_4+r_5)/2$, and the third from $r_4\ge(2-r_5)/4$.

A row cannot cover two disjoint pairs. In (4) replace the four endpoints by the four smallest coordinates. If one or fewer terms are positive the sum is at most $1/2$. Two positive terms have sum below $2/3$. Three positive terms have sum below $3/2-(2-10/9)=11/18$. Four positive terms give $r_5<22/27$.

If $L>1$, (3) also excludes two incident pairs: the second alternative would force their two complementary coordinates to have sum greater than one, contrary to (2). Thus $L>1$ needs at least ten rows. This proves the relevant bound for six to nine rivals.

We now show that $L>8/9$ needs at least six rows. Call a coordinate low if it is below $1/9$. There can be at most one low coordinate. If there is one, the largest satisfies
$$
 r_5<\frac{4/3+r_1}{2}<13/18
$$
by summing $r_5+r_i<10/9$ over $i=2,3,4$. Any triple of the other four coordinates has complementary mass at most $r_1+r_5<8/9$. Equation (3) then excludes a row covering two incident pairs among these four. Their six pairs need six rows.

Suppose now there is no low coordinate. All pairs covered by a row intersect pairwise, hence are a star or lie in a triangle. A star of at least three edges would require by (3) that a set of at least four points have complementary mass above $8/9$, impossible since $r_5<22/27$. Each row covering at least two pairs is therefore contained in a triangle whose complementary pair has mass above $8/9$. Enlarge its covered pairs to that triangle purely for the counting argument. Call the complementary pair heavy. The ten pairs would require at least three distinct such triangles among five rows.

If all heavy pairs intersect, they form a star or lie in a triangle. In the star case none of the complementary triangles covers an edge through the center, so four additional single-edge rows are needed. In the triangle case all three edges of the triangle on the heavy vertices are missing from the complementary triangles, so three additional rows are needed. Either is impossible with five rows.

Finally suppose two heavy pairs $ab,cd$ are disjoint and denote the fifth vertex by $e$. No heavy pair can use $e$. Otherwise, after relabelling, $ae$ is heavy, so
$$
 2+r_a=r_a+r_b+r_c+r_d+r_a+r_e>8/3.
$$
Then $r_a>2/3$ and one of $r_c,r_d$ exceeds $4/9$, contradicting (2). Consequently every complementary triangle contains $e$ and covers only one of the six edges among $a,b,c,d$. Again at least six rows are needed. This proves the upper bounds.

## 4. Six rivals in any dimension

The support bound leaves $s=6$ as the only additional case. We will exclude $L>1$. If $t=2$ or $4$ reduce to $t=2$ by complements. Put $w'=r/2$ and $\alpha=1-L/2<1/2$. For each row let $S$ be the union of the pairs it covers in (1) and write $u=b\cdot w'$. Then $u\le\alpha$ when $S\ne\varnothing$, and each $j\in S$ satisfies $b_j\ge L-1+2u$. Hence
$$
 w'(S)\le u/(L-1+2u)\le\alpha.
$$
These sets cover every pair. Each point must be contained in at least three sets since the union of sets containing it has weight one. Their weighted average degree is then at least three, impossible with six sets of mass below $1/2$. This is the two-copy covering reduction used on the remainder vector. The cases $t=0,1,5$ are already excluded by rounding.

It remains to rule out $t=3$. By (1) every triple has mass at most $3-L<2$, hence every triple has mass above one by taking complements. We first show that triples covered by one row must meet in at least two elements.

* Two complementary triples would give, by averaging, $L\le\sum_j(1/2-r_j)_+$. This sum equals $\sum_j(r_j-1/2)_+$ since $\sum r_j=3$. Choose the side with at most three positive terms. At most two terms give at most one. Three terms give less than $1/2$ by the triple mass bounds.
* If the triples meet at just $i$, write their other points as disjoint pairs $ab,cd$, ordered so $r_a\le r_b$ and $r_c\le r_d$. Let $z=\min(b_a+b_b,b_c+b_d)$, with the subscript on $b$ denoting a coordinate of the score row. To minimize the cost on each pair for given $z$, use the smaller remainder first. The common excess is at most
  $$
   1-r_i+z-(r_a+r_c)\min(z,1)-(r_b+r_d)(z-1)_+.
  $$
  It suffices to test $z=0,1,2$ by linearity on each segment. At zero the result is at most one, at one it equals $2-r_i-r_a-r_c<1$, and at two it equals the remaining sixth coordinate, at most one.

A family of triples intersecting pairwise in at least two points either shares a fixed pair or lies within a fixed four-set. Indeed take $ija,ijb$. A third triple missing $i$ or $j$ must contain $a,b$ and the other common point, forcing every triple into these four coordinates.

For any covered star of triples sharing a pair $P$ and using alternative third elements in $U$, the minimum leaf argument of (3) gives
$$
                 L\le\max(2-r(P),\,3-r(P\cup U)).
$$
If at least two triples are covered, either $r(P)<1$, or $|U|=2$ and the two complementary elements have mass above one. If a covered family lies in a four-set, complement all triples and replace $r,b$ by $\mathbf1-r,\mathbf1-b$. The same argument applies. Consequently every row can be counted as covering just one triple or as covering some of the following four-element families of triples:

* all triples containing a pair of mass below one,
* all triples disjoint from a pair of mass above one.

Complement everything once, if necessary, so the coordinate $e$ farthest from $1/2$ satisfies $r_e\ge1/2$. Every pair involving $e$ has mass at least one. Study the ten triples containing $e$, identified with pairs on the other five coordinates. A row of the first kind covers at most one of the ten. A row of the second kind covers none if its defining pair uses $e$, and otherwise covers the triangle complementary to that heavy pair on the five other coordinates.

These heavy pairs intersect pairwise. Two disjoint ones would leave a fifth coordinate of mass below $1-r_e$, impossible. If they share a center $h$, no complementary triangle covers a pair through $h$, so four rows covering at most one pair each are already needed. At most two triangle rows remain. Two triangles complementary to incident pairs jointly cover at most five edges, leaving at least one pair uncovered. More explicitly, if there are zero, one or two triangle rows the respective maxima with six rows are six, eight and nine covered pairs. If the heavy pairs have no common center, they form a triangle. Its own three edges cannot lie in any complementary triangle and cannot arise from first-kind rows because their masses exceed one. These three triples thus require actual single-triple rows. Even if the remaining three rows each cover four triples, the total is at most fifteen of the twenty triples. This proves the upper bound with six rivals.

## 5. Matching constructions

Extra probes may duplicate existing probes. They do not change the set of possible score comparisons at any budget. All constructions use at most the permitted number of rivals.

**Full layers.** On $s$ probes take one rival for each $t$-set with $1\le t\le\min(s-1,N)$, and use
$$
 Nw=(N-t)e_1+\frac ts\mathbf1,\qquad
 v_T=\mathbf1_T-\frac{t+(N-t)\mathbf1_{\{1\in T\}}}{N}\mathbf1
              +\epsilon\mathbf1,\qquad
 0<\epsilon<\frac1{N(N+1)} .
$$
At $w$ all rival scores are $\epsilon-t(1-t/s)/N$. If at least $t$ ordinary probes other than 1 occur in a word through $N$, choose any $t$ of them. Otherwise choose a set containing the support and 1. The chosen row scores at least $\epsilon$. At the private word $(N-t)e_1+\mathbf1_T$ every other row scores below zero. A word $(N+1-t)e_1+\mathbf1_T$ for any $T$ avoiding 1 beats all rows. Thus the loss is at least $t(1-t/s)/N$, and the additional requirements hold. This supplies the one-copy case and the entries using $t=1$ or the complete pair layers. If $s=1$, the zero bound is immediate.

**Four rivals.** Label the probes $a,b,c,d$. Use
$$
 Nw=(N-2)e_b+(1,3,3,3)/5 .
$$
Take $v_i=\mathbf1_{S_i}-H_i\mathbf1/N+\epsilon\mathbf1$ for the following sets and thresholds, with $\epsilon$ as above.

| Set | Threshold $H_i$ | Private pair |
|---|---:|---|
| $a$ | $1$ | $ab$ |
| $bc$ | $N$ | $bc$ |
| $bd$ | $N$ | $bd$ |
| $cd$ | $2$ | $cd$ |

At $w$ all rows score $\epsilon-4/(5N)$. Every word through $N$ containing $a$ is covered by the first row. A word containing both $c,d$ is covered by the last. Otherwise $bc$ or $bd$ contains its entire support. For each private pair take the pair plus $N-2$ copies of $b$. The designated rival scores $\epsilon$ and the others below zero. At length $N+1$ use $N-1$ copies of $b$ and one each of $c,d$. All rows are strictly negative.

**Five rivals.** Use probes $a,b_1,b_2,c_1,c_2$ in that order and
$$
 Nw=(N-2)e_a+(6,2,2,4,4)/9 .
$$
The same row formula works with these choices.

| Set | Threshold $H_i$ | Private pair |
|---|---:|---|
| $b_1c_1c_2$ | $2$ | $b_1c_1$ |
| $b_2c_1c_2$ | $2$ | $b_2c_1$ |
| $ab_1b_2$ | $N$ | $b_1b_2$ |
| $ac_1$ | $N$ | $ac_1$ |
| $ac_2$ | $N$ | $ac_2$ |

Every chosen set has remainder mass $10/9$, so all rows score $\epsilon-8/(9N)$ at $w$. Any word through $N$ using some $b_i$ and some $c_j$, or both $c_j$, is covered by one of the first two rows. Otherwise one of the last three sets contains its support. Add $N-2$ copies of $a$ to each private pair and use $N-1$ copies of $a$ and one each of $c_1,c_2$ for the first joint win at $N+1$. The same inequalities apply. This finishes all claimed entries. ∎

## 6. Earlier work and scope

The complete layers are the earlier Graviterra margin construction. At length two the optimal weighted pair-cover values $3/5$ and $5/9$ are classical, summarized in [Hall, Horsley and Stinson, Section 3](https://arxiv.org/pdf/2309.00213#page=5). They yield the corresponding losses $2/5$ and $4/9$ by indicator rows. The issue here is excluding larger losses with arbitrary real entries and every possible continuous optimum, then extending the value in units of $1/N$ to every budget $N\ge2$, including the one-copy transition. The proof uses only the stated observation model. It has no separate Lean verification.
