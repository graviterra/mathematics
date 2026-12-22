# The generic rank law for varying arithmetic coefficients

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the old completed seven-reading diagram, with coefficient field $B$ and ordered chamber $(X,\mu)$. Work inside the original full arithmetic rank lattice. Write $\Lambda$ for its [arithmetic scalar ring](ARITHMETIC.md), $k$ for the residue field, and $\nu$ for the normalized valuation on representatives. The image of a constant graph-defined scalar $c$ has rank $\max(0,1-\nu(c))$.

Consider a strongly measurable function $x\mapsto c(x)\in\Lambda$ for the arithmetic rank metric. It acts by the operator $U$ obtained by pasting these scalar graphs along the old central events, first for simple functions and then by rank completion. This is an assertion about measurable choices among the full arithmetic scalars. The resulting operator need not be central in the full lattice, because the event projections are central only for the old diagram. It commutes with the old operator algebra $A$ and preserves all old labels by inclusion. These statements follow first for simple functions, then by continuity. For every polynomial $p\in B[t]$,
$$
               r(p(U))=\int_X\max(0,1-\nu(p(c(x))))\,d\mu(x).
                                                                    \tag{1}
$$
This follows from the [isometry for measurable coefficient functions](CHAMBER.md#3-a-measurable-scalar-on-the-chamber). All polynomial operations here are pointwise in $\Lambda$.

**Criterion.** The following properties are equivalent.

1. Every finite test of $U$ over $D$ has the [generic rational specialization rank](SPECIALIZATION.md).
2. Every nonzero $p\in B[t]$ yields an operator $p(U)$ of rank one.
3. The residue $\overline{c(x)}\in k$ is transcendental over $B$ almost everywhere.

The first implies the second because each fixed polynomial uses only old coefficient graphs, and all rational specializations outside finitely many roots give units. The second is equivalent to the third by (1). A positive normalized valuation gives a strict rank loss. The exceptional sets may be united over all nonzero polynomials since $B$ is countable. In particular, even a varying choice of nilpotent errors cannot change this criterion.

We prove the converse in a wider form which also determines simultaneous ranks for several operators.

## 1. Independent coefficient lists

Work in any ranked extension of $D$. Suppose a division ring $K$ of distinguished operators contains the constant old $B$ as a central subfield and all its nonzero members preserve the old predicates diagonally. An operator preserving the old graph of $a\in A$ commutes with $a$. Thus every member of $K$ commutes with $A$, even when the members need not commute with one another.

For any $B$-linearly independent $w_1,\ldots,w_s\in K$ put
$$
          H_W(v)=(w_1 v,\ldots,w_s v)\qquad(v\in V^l),
$$
where $V$ denotes the space of the extension and $W$ the span of the list. For every old predicate $P\le (V^l)^s$,
$$
                         s\,r(P\cap H_W(V^l))\le r(P).            \tag{2}
$$
As in [the whole-chamber rank bound](ALGEBRAIC.md#2-a-rank-bound-valid-over-the-whole-chamber), a minimizing old predicate for the difference of the right and left sides can be taken invariant under $A$. It is a measurable pasting of coefficient subspaces $[S]$ for $S\le B^{ls}$, with countably many pieces. The list splits over each old central projection by commutation.

On a piece of positive mass normalize ranks there to one. The vectors $v$ with $H_W(v)\in [S]$ satisfy a matrix of equations over $K$. Elimination over a division ring gives some $h$ coordinates onto which that kernel projects isomorphically, so its normalized rank is $h$. In detail the prescribed operators give a representation of the matrix operations and inverses used in elimination, also on this piece. Project $S$ onto these $h$ positions in each of the $s$ blocks. No nonzero $B$-linear equation holds on the resulting list vectors, since each of the $h$ input coordinates is free and the $w_i$ are independent. A nonzero coefficient from $K$ acts invertibly even on the piece. Thus $\dim_B S\ge sh$. This proves (2) by pasting and rank continuity.

## 2. A coefficient calculation without conjugators

Let $X\subseteq V^a$ be any old label, and $P=(p_{ij})$ a $b\times a$ matrix over $K$. Take a finite-dimensional nonzero $B$-space $W\subset K$ of dimension $s$ and a space $W'$ of dimension $s'$ containing $W$ and all $Wp_{ij}$. For each entry form the matrix $M_{ij}$ of **right multiplication** by $p_{ij}$ from $W$ to $W'$ in fixed $B$-bases. Put
$$
                \Psi=(M_{ij}^{\mathsf t})_{i,j}:X^{s'}
                                     \longrightarrow (V^b)^s,
$$
with copy and coordinate indices interleaved in the evident order. All coefficients are in $B$ and this is an old rank test. Crucially,
$$
                      \Psi H_{W'}(v)=H_W(Pv)\qquad(v\in X).
$$
Indeed the row indexed by $w\in W$ in the chosen basis evaluates the expansion of $w p_{ij}$ in the basis of $W'$. This identity accounts for both the right multiplication and the transpose.

The old image of $\Psi$ contains $H_W(PX)$. By (2) its rank is at least $s\,r(P|_X)$. The old kernel of $\Psi$ contains $H_{W'}(\ker(P|_X))$, since all coefficients preserve $X$. By (2) it has rank at least $s'(r(X)-r(P|_X))$. Therefore
$$
                  \boxed{\quad s\,r(P|_X)\le r(\Psi)
                                      \le s'\,r(P|_X).\quad}        \tag{3}
$$
Whenever $K$ is right amenable over $B$, meaning $s'/s$ can be arbitrarily close to one for each finite list of entries, (3) determines all such ranks. Equivalently $r(P|_X)$ is the infimum of $r(\Psi)/s$ over these choices. Every commutative field works by using the spans of monomials in the entries and polynomial growth. The [projected-kernel identity](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) then gives every finite term rank, and intersections and completion identify the generated ranked diagram. No conjugators for the new coefficients are needed. This argument applies to the Gaussian diagram with its prescribed old $B$. For other base diagrams the [center-based calculation](FOLNER.md#6-arbitrary-ranked-extensions-over-a-prescribed-center) uses different hypotheses.

## 3. The single operator law

If condition 2 holds, the old coefficients and $U$ generate $K=B(U)\cong B(t)$. Nonzero polynomial operators preserve old predicates by inclusion and are units by rank-nullity and strictness, so they preserve each old predicate setwise. Their inverses have distinguished graphs. Thus Section 2 applies.

For a pencil $P(t)=P_0+tP_1$ over $B$ on an old domain $X$, let $W=\langle 1,t,\ldots,t^{s-1}\rangle$ and $W'=\langle 1,t,\ldots,t^s\rangle$. The map $\Psi$ is the block row list $P_0 v_i+P_1 v_{i+1}$ for $0\le i<s$. Substitute
$$
                        v_i=\sum_{j=0}^{s}q_j^i y_j
$$
with distinct rationals $q_j$. The input change is invertible on $X^{s+1}$. The output is the first $s$ Vandermonde rows applied to $(P(q_j)y_j)_j$, hence its rank differs from $\sum_j r(P(q_j)|_X)$ by at most $b$, the output arity of the pencil. Let $s$ increase along any sequence of distinct rationals. By (3), the pencil rank at $U$ is exactly the generic rational limit. The two-pencil identity proves condition 1.

Consequently one can test a varying arithmetic scalar through the residue field alone for genericity. An action by an abstract copy of $\mathbb Q(t)$ requires only transcendence of those residues over $\mathbb Q$ almost everywhere. Genericity over the old parameters requires transcendence over $B$ almost everywhere. The two conditions coincide if $B$ is algebraic over $\mathbb Q$.

For several commuting arithmetic operators the field hypothesis of Section 2 must hold for the **actual operators**. It suffices that every polynomial evaluation over $B$ in the named operators is either zero or a unit of the ranked operator ring. The nonzero evaluations then preserve the old predicates setwise by rank-nullity, and adjoining their inverses gives a field $K$ extending $B$. Section 2 determines all joint ranks from that field and the named elements in it.

Relations in the residue field alone need not lift. For example take constant arithmetic scalars $c,d$ with $d=c+[2^{\lceil N/2\rceil}]$. They have the same residue but $d-c$ has rank $1/2$, so this pair fails the actual field hypothesis. No such ambiguity arises under the transcendence condition in the single-operator criterion.
