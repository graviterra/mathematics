# Graviterra | Exact cost and closedness for every Gaussian relation

**Written theorem** · [Scalar cost](DEGREE.md) · [Plücker degree and flags](OCCURRENCE-FLAGS.md) · [Proof guide](INDEX.md)

How many uses of the hidden graph does it take to construct an arbitrary completed relation? There is an answer using only the ranks of its polynomial sections. It works without any invariance of the relation under old operators. In particular **a limit of relations constructible with $h$ uses is itself constructible with $h$ uses**.

## 1. What to measure

Use the old completed Gaussian diagram $D$, the distinguished scalar $t=U$, and the completed diagram $D_1$ obtained by adjoining its graph. Let $V$ be the unary space. A relation $R\in(D_1)_m$ is a subspace of $V^m$. Old labels are free, arbitrary auxiliary variables are allowed, and a use is one occurrence of the graph of $t$ in a finite term. In particular cost at most $h\in\mathbb Z_{\ge0}$ is equivalent to
$$
       v\in R\quad\Longleftrightarrow\quad
                    \exists e\in V^h,\quad (v,e,te)\in L            \tag{1}
$$
with $L$ a **single old label**, by [elimination of other witnesses](DEGREE.md#1-converting-a-finite-construction-to-a-single-old-relation).

For $n\ge1$ let $H_n(R)$ be the largest **old** subspace of lists $(v_0,\ldots,v_{n-1})$ on which
$$
                \operatorname{ev}_t(v)=\sum_{i=0}^{n-1}t^i v_i\in R .
$$
It exists by taking the closed sum of all such old labels. Use $H_0=0$. Equivalently, writing $\sigma_a$ for the automorphism of $D_1$ over $D$ induced by $t\mapsto t+a$,
$$
     H_n(R)=\bigcap_{a\in\mathbb Q}
                 \{v:\operatorname{ev}_{t+a}(v)\in \sigma_a R\}.     \tag{2}
$$
Indeed the right side is invariant under the infinite translation group. Its fixed labels are old by [the specialization proof of descent](STABILIZERS.md#2-infinite-subgroups-and-local-specialization). Every old solution at $a=0$ lies in every translate. The formula refers to meets in the completed diagram. It can be computed in the original function model, where meets are literal.

Use local ranks $r_x$ on the [ordered chamber](CHAMBER.md), with $r_x(V)=1$, and write $r$ for their integral. Identities and inequalities for profiles are understood almost everywhere. Equivalently apply each rank calculation after restriction to every old central event. These projections commute with the new scalar, so all constructions below restrict, including (2).

**Theorem.** Define
$$
    \Delta_x(R)=\sup_{n\ge1}\left(n\,r_x(R)-r_x(H_n(R))\right).
$$
Then
$$
 \boxed{\qquad
   \operatorname{cost}(R)=
          \left\lceil\operatorname*{ess\,sup}_x\Delta_x(R)\right\rceil .
       \qquad}                                                   \tag{3}
$$
Infinity is allowed. Equivalently one may take the supremum of the same rank deficits using the normalized average on each positive old central event, then round up. The nonnegative integers $h$ give closed sublevel sets for the rank metric.

## 2. Why $h$ uses can lose at most $h$ ranks

At $n$ distinct rational shifts $a_j$, the evaluations of a length-$n$ list are independent coordinates. This is the Vandermonde change of basis over $B(t)$, where $B$ is the [old field of constants](DEPTH.md). In particular $r(H_n(R))\le n r(R)$ for every relation.

For a presentation (1) choose independently $v^{(j)}\in\sigma_{a_j}R$ and witnesses $e^{(j)}$. Interpolate them at $t+a_j$ to polynomials $v(z),e(z)$ of degree below $n$. The space of $v$ lists before any additional constraint has rank $n r(R)$. Require that the coefficient of $z^{n-1}$ in $e$ vanish. This loses at most $h$ rank, also after projection onto $v$.

Now $(v(z),e(z),z e(z))$ has degree below $n$ and lies in $L$ at the $n$ chosen points. Interpolation places **all its coefficients** in $L$ since $L$ is linear over the acting field. Thus it lies in $L$ at every $t+a$. By (2) we have produced lists in $H_n(R)$ and proved
$$
                         n\,r(R)-h\le r(H_n(R)).                  \tag{4}
$$
The same proof on each old event gives $\Delta_x(R)\le h$.

For fixed $n$ and a finite set of shifts, the rank in (2) before taking the full intersection is continuous as a function of $R$. This uses the isometric action of substitutions and continuity of preimages and intersections. The rank of (2) is the infimum of these continuous quantities by completeness and finite rank. Hence the deficit in (4) is lower semicontinuous, also on each old event. Every rank limit at a fixed budget satisfies all the same inequalities.

## 3. Recovering the polynomial generators

Put $d_n=r(H_n(R))$. Let $F_j$ be the old image of $H_{j+1}(R)$ on its last coordinate and put $F_{-1}=0$. Shifting a list one place by multiplication by the indeterminate gives $F_{j-1}\subseteq F_j$. This follows directly from (2), since every $\sigma_a R$ is linear over $B(t)$. Truncating the lists with zero top coordinate identifies the kernel with $H_j(R)$. Thus
$$
                 d_{j+1}-d_j=r(F_j).
$$
In particular $r(F_j)$ increases to a limit at most $r(R)$ by $d_n\le n r(R)$. The same statements hold locally. All indices here are countable.

Using [old complements and comparison](COMPLEMENTS.md), split $F_j=F_{j-1}\oplus E_j$ and choose an old linear section of the leading coefficient on $E_j$. Its polynomial evaluation has the form
$$
          P_j(z)v=\sum_{i=0}^j z^i P_{ji}v,\qquad
                     v\in E_j,\qquad P_{jj}v=v .                 \tag{5}
$$
Each $P_{ji}$ is an old map. In particular $P_j(t)E_j\subseteq R$. Write $b_j(x)=r_x(E_j)$. Then
$$
 \begin{aligned}
       r_x(H_n(R))&=\sum_{j<n}(n-j)b_j(x),\\
       n r_x(R)-r_x(H_n(R))
        &= n\left(r_x(R)-\sum_{j\ge0} b_j(x)\right)
                  + \sum_{j\ge0}\min(n,j)b_j(x).
 \end{aligned}                                                   \tag{6}
$$
Both terms on the last line are nonnegative. They increase with $n$.

**The finite sums of $P_j(t)E_j$ are direct and each $P_j(t)$ is injective.** For finitely many indices reverse each polynomial separately to $Q_j(z)=z^j P_j(1/z)$. The map
$$
           (v_j)\longmapsto\sum_j Q_j(0)v_j=\sum_j v_j
$$
is injective by the choice of old complements. Its generic version at $z=t^{-1}$ is still injective. To see this, for any old polynomial matrix $Q(z)$ on an old domain, of degree $b$ and output arity $m$, multiply polynomials of length $k$ by $Q(z)$. The triangular coefficient map has rank at least $k\,r(Q(0))$ by its diagonal. Evaluating at $k$ distinct points $t^{-1}+a$ loses at most $bm$ by the top $b$ coefficients, and gives $k\,r(Q(t^{-1}))$ by interpolation and the fractional linear automorphisms over $D$. Let $k$ tend to infinity. This proves the claimed generic rank inequality. Rescaling each input by $t^j$ gives the assertion for $P_j(t)$.

Consequently the closed sum of the evaluated sections has local rank $\sum_j b_j(x)$. Equation (6) now has a simple interpretation. Finite $\Delta_x$ requires the sections to fill the relation at $x$, and then $\Delta_x$ is their first moment $\sum_j j b_j(x)$.

## 4. A single finite construction for countably many chains

Suppose $\Delta_x(R)\le h$ almost everywhere. By (6),
$$
        \sum_j b_j(x)=r_x(R),\qquad \sum_j j b_j(x)\le h .
$$
Use old comparison successively to place $E_j^j$ for $j\ge1$ in disjoint complementary old summands of $V^h$, by old injections $\iota_j$. At each step the remaining complementary profile suffices. The zero-degree part requires no space. These old maps commute with the scalar action on their domains.

For each $j\ge1$ form the old relation consisting of the triples
$$
 \left(
   \sum_{i=0}^j P_{ji}v_i,\quad
   \iota_j(v_0,\ldots,v_{j-1}),\quad
   \iota_j(v_1,\ldots,v_j)
 \right),\qquad v_0,\ldots,v_j\in E_j .
$$
For $j=0$ take $(v_0,0,0)$ with $v_0\in E_0$. Let $L_N$ be the sum through $j=N$. When we impose the final equation of (1), the directness of the state summands forces each chain separately to satisfy $v_{i+1}=tv_i$. Conversely each such choice works. Thus the single term (1) applied to $L_N$ gives exactly
$$
                         \bigoplus_{j\le N} P_j(t)E_j .
$$
The $L_N$ form an increasing sequence in the **fixed** old arity $m+2h$, so they converge in rank to an old label $L$. Formula (1) is continuous in $L$. The displayed sums converge to $R$ by inclusion and equality of limiting ranks. Therefore (1) with this one $L$ is exactly $R$. This argument avoids any assumption that infinite lists of vectors can be treated as extra coordinates in a finite formula.

Together with Section 2 this proves (3) and closedness. When $h=0$, only $E_0$ survives, and the proof says precisely that $R$ is old.

## 5. Optimal approximation from inside

The same calculation answers a stronger quantitative question. Among all subrelations $T\subseteq R$ of cost at most $h$, there is one with **simultaneously maximal local ranks**. They are
$$
     \boxed{\qquad
       a_h(x)=\inf_{n\ge1}\frac{r_x(H_n(R))+h}{n}.
      \qquad}                                                     \tag{7}
$$
The minimum rank distance subject to inclusion is $\int_X (r_x(R)-a_h(x))\,d\mu$. This is an inner approximation theorem. Unrestricted best approximants may leave $R$.

For the upper bound use $H_n(T)\subseteq H_n(R)$ and (4). For existence first let $n$ tend to infinity to see $a_h\le\sum_j b_j$. Starting at degree zero, take all available $b_j$ until reaching $a_h$, possibly using only part of the last rank. In formulas the retained profiles are
$$
           c_j=\min\left(b_j,\left(a_h-\sum_{i<j}b_i\right)_+\right).
$$
These are measurable, sum to $a_h$, and satisfy $\sum_j j c_j\le h$. Indeed if the last nonzero retained degree is $l>0$, all earlier ranks were taken and the cost is $l a_h-r_x(H_l(R))\le h$. If every rank is taken, this follows by taking the limit in (6) with $a_h$ in place of $r_x(R)$. If only degree zero is used, the cost is zero. Choose old subsummands of $E_j$ of these profiles and apply the same construction of Section 4. This attains (7).

In particular the closed sum of **all** finite subrelations of $R$ has profile
$$
                  \sum_{j\ge0} b_j(x)=\lim_{n\to\infty}
                                  \frac{r_x(H_n(R))}{n}.
$$
Indeed it contains all the finite sums of Section 3. Conversely any finite collection of finite subrelations has a finite sum inside $R$ and (7) bounds its rank by this profile. This gives an intrinsic criterion for being generated from below by finite constructions.

## 6. Relation to the degree and interpolation formulas

For a coefficient subspace $S\le B(t)^m$, the numbers $b_j$ count the column degrees equal to $j$ in a reduced polynomial basis of $S\cap B[t]^m$. In fact (2) is a coefficient-space test. After clearing denominators in equations for $S$, belonging at all shifts is the vanishing of a vector polynomial at infinitely many distinct points, hence the vanishing of its coefficients. The polynomial lists are therefore the usual degree-bounded sections of $S$, evaluated on the unary space. Independence of the leading columns gives the count $\sum_{j<n}(n-j)b_j$. This recovers the [reduced Plücker degree](OCCURRENCE-FLAGS.md#1-polynomial-columns). A single nonconstant scalar graph of degree $d$ has only $b_d=1$ and hence $a_h=\min(1,h/d)$.

There is also a direct finite rank test for each deficit. Fix $n$ distinct shifts and use the values there as coordinates for a length-$n$ polynomial. At any further shift its value is a linear combination of those $n$ values by Lagrange interpolation. The interpolation matrix is a Cauchy matrix up to row and column factors, all nonzero. They preserve the respective shifted labels. Thus $n r(R)-r(H_n(R))$ is the supremum of the [Cauchy comparison ranks](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters) with these $n$ sources and all finite further lists of distinct rational shifts. Here one works over $B(t)$ itself. Algebraically independent substitutions are unnecessary.

The proofs use the established old splitting by measurable profiles, scalar substitutions on the enlarged diagram and descent of translation-invariant labels. They are written proofs. The [Lean checks](formal/README.md) for finite chains and for scalar lower bounds do not by themselves prove (3) or (7).
