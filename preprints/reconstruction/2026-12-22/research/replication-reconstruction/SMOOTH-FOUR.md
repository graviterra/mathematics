# A four-probe threshold at a smooth top vertex

**Graviterra** · Independent composition

Use the parity-complete characterization in [DESCENT.md](DESCENT.md), with
$D=\{0,q\}\cup V$ and $|V|=14$. Say the top vertex $q$ is **smooth** when
the primitive edge directions there form a lattice basis.

**Proposition (finite verification).** If $q$ is smooth then $N\ge29$.
At $N=29$ one has $T=30$, and up to unimodular changes of lattice
coordinates fixing the origin and preserving costs there are exactly
three such configurations. The construction in [CEILING.md](CEILING.md)
is the third one in [the log](checks/smooth_four.log).
The [quotient calculation](QUOTIENT-FOUR.md) also rules out simple top vertices of indices two through six in this budget range. Higher indices and nonsimple vertices require separate arguments.

## A forced coordinate system

The origin and $q$ are nonadjacent by descent. The four neighbors of $q$
are therefore contacts, and by emptiness each edge vector is primitive.
Use the **negatives** of these four edge vectors as a lattice basis.
After permuting coordinates we may suppose $q$ is sorted. Every deficit
$g=q-v$ is coordinatewise nonnegative, since the edge directions generate
the tangent cone. The four unit deficits are present. Write
$G=\{0,q\}\cup\{q-v:v\in V\}$, which represents all parities.

For two distinct contact deficits $u,v$ the sum of their two contacts
is a strict solution for the exposing forms. Consequently formula (2) of
[DESCENT.md](DESCENT.md) gives
$$
 q-u-v=\sum_{j=0}^{s-1}2^j g_j,\qquad g_j\in G .
$$
Thus $u+v\le q$ coordinatewise. In any one coordinate there are at least
seven odd contact deficits. Pairing a contact deficit with a different
one odd there proves $0\le g_i<q_i$ for every contact deficit. In
particular $q_i\ge2$, and all contacts in this basis are positive.

The coefficients of the original cost are positive integers, since every
unit deficit is a strict drop in cost. Put $S=\sum_i q_i$ and $m=S-1$.
Each anchor contact $a_i=q-e_i$ has coordinate sum $m$, so $N\ge m$.
If $N=m$, positivity of all anchor coordinates forces every cost
coefficient to equal one. Therefore it suffices to classify the sorted
configurations with $S\le30$ using coordinate sum as cost. This new cost
is admissible whether or not the original coefficients equal one.

Write $K=\operatorname{cone}(V)$. Each lattice point of $K$ of positive
coordinate sum at most $m$ must be on a contact ray. Indeed any point off
those rays satisfies all exposing forms strictly and has coordinate sum
at least $S$ by descent. Each contact is primitive by emptiness.

## The finite verification

Run `python3 -SB smooth_four.py` in the checks directory. The
[script](checks/smooth_four.py) uses the signed minors from
[four_probes.py](checks/four_probes.py) and standard library integer
arithmetic.

1. Enumerate the sorted $q_i\ge2$ with $S\le30$, primitive $q$ and parity
   distinct from zero and every unit. To test the four anchors, use the
   invertible map $W(y)=|y|q-my$, with $|y|=\sum_i y_i$ a linear form.
   It preserves coordinate sum and sends $a_i$ to $m e_i$. At any
   $1\le r<m$, let $b_i=rq_i\bmod m$ be least nonnegative residues.
   If $\sum b_i\le r$, equality holds by congruence. Then
   $(rq-b)/m$ is a nonzero integral point of cost $r$ in the anchor cone.
   It cannot be a multiple of a primitive anchor, and no other contact lies
   in that cone. Reject such $q$. This leaves 159 choices.

2. Enumerate deficits $0\le g_i<q_i$ for the ten unassigned parities. Both
   $g$ and $q-g$ must be primitive by emptiness. Put $w=W(q-g)$.
   It must have a negative coordinate since the contact is outside the
   anchor cone, and at least two positive coordinates since a sole positive
   coordinate would express that anchor in the other rays. For each $r,b$
   from step 1, set $k=(\sum b_i-r)/m$ and try
   $z=b-m\mathbf 1_A$ for every $k$-subset $A$ of the coordinates. Each
   $z$ is $W(y)$ for an integral $y$ of cost $r$. If for any $i\in A$
   with $w_i<0$ the vector $z-(z_i/w_i)w$ is nonnegative and nonzero,
   then $y$ combines the contact and at least one anchor with positive
   coefficients. It is a forbidden cheap point off the rays. Reject that
   deficit. There remain 136 choices of $q$ with all parities populated.

3. In the digit identity above, the next digit has the parity of the
   residual and fits coordinatewise below it. Subtract a forced digit
   and halve. For a forced pair remove any digit violating the bound,
   and stop the descent when multiple choices remain. For a tentative
   digit paired with a fixed one, only test for existence of a fit.
   Repeat until stable, then branch over every choice in a smallest
   undecided parity. This gives 9,937 complete tables.

4. For each table enumerate all supporting planes of $K$ through three
   independent contacts. They suffice since each facet has rank three.
   Each ray belongs to such a triple for each incident facet, by basis
   extension in that facet. Intersect the incidence sets of those facets
   to test extremality of each contact. Exactly 486 tables pass.

5. Check the positive integer grid of coordinate sum at most $m$ against
   all facet inequalities, using the first three coordinates to bound the
   last by integer division. Reject any primitive point inside $K$ other
   than the contacts. Exactly three tables remain, all with
   $q=(3,7,9,11)$. Conversely each is valid. The top lies strictly inside
   the anchor cone, since $W(q)=q>0$, and the entire hull is in $K$.
   At cost $S$ only $q$ occurs. At smaller positive cost a lattice point
   of the hull must be a multiple of a contact by the grid test, and
   extremality permits only the contact itself. This proves emptiness.

The three tables have distinct deficit lists, and no nontrivial coordinate
permutation preserves the sorted $q$ since its entries are distinct.
Any equivalence must permute the four edge vectors at $q$, so these three
are inequivalent. All three realize budget 29 directly. ∎
