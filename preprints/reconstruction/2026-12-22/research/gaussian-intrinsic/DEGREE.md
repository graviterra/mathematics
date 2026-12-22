# Exact cost of a rational function of the hidden shear

**Graviterra · Gaussian flags and quantitative reconstruction · Written theorem** · [Lean checks of the Cauchy argument, rank bounds and encoding](formal/README.md)

What can we recover with $h$ uses of the hidden graph? Take all completed old observations $D$ as free parameters. Count the occurrences of the single new graph $y=Ux$ after expanding a finite expression built by sums, intersections, rational images and preimages. Reusing a **value** through auxiliary coordinates is free. Two separate applications to independent inputs count twice. The [specialization bound](SPECIALIZATION.md) gives an upper bound on the exceptional rank variation for this budget. Here we calculate the optimal approximation error itself.

Write $B$ for the old coefficient field. For a nonconstant $f=p/q\in B(t)$ in lowest terms, put $d=\max(\deg p,\deg q)>0$. Let $\Gamma_f$ be the graph of $f(U)$, $\ell$ the normalized operator rank and $\rho$ the subspace rank distance. For an occurrence budget $h\in\mathbb Z_{\ge 0}$ set $w=\min(1,h/d)$.

**Theorem.**
$$
\begin{aligned}
 \min_{R\ {\rm binary},\,\mathrm{cost}(R)\le h}
                   \rho(R,\Gamma_f) &=1-w,\\
 \min_{\mathrm{cost}(\Gamma_T)\le h}\ell(T-f(U)) &=1-w .
\end{aligned}                                                       \tag{1}
$$
The second minimum ranges over **total maps**. For their graphs the subspace distance is twice the operator rank error. For arbitrary binary relations with prescribed rank $a\in[0,2]$, the exact optimum is
$$
 \boxed{\quad
   \min_{r(R)=a,\ \mathrm{cost}(R)\le h}\rho(R,\Gamma_f)
              =1-\min\{a,2-a,h/d\}.\quad}                          \tag{2}
$$
Thus the exact cost of $\Gamma_f$ is $d$. The same statements hold on every positive old central event, using the normalized ranks there. A constant in $B$ costs zero.

For example, the best total operator approximating $U^7$ with three uses agrees with $U^7$ on a subspace of rank $3/7$. The minimum difference rank is $4/7$. The best unrestricted relation is obtained by retaining just that part of the graph. If one prescribes rank one for the relation, the same subspace distance $4/7$ is possible by allowing a multivalued part.

## 1. Converting a finite construction to a single old relation

Use a formal variable $t$ in place of $U$. Any expression of cost at most $h$ has a presentation by **one old label** $L$ in $2+2h$ slots,
$$
        (x,y)\in R(t)
          \quad\Longleftrightarrow\quad
        \exists e\in W^h\quad (x,y,e,te)\in L.                     \tag{3}
$$
Introduce variables at each occurrence of the new graph, retain the remaining old tests, rational equalities and witnesses, and eliminate the other witnesses by projection. Unused slots can be set to zero. Conversely (3) uses at most $h$ graphs.

We may perform calculations with finitely many algebraically related auxiliary scalars in any extension field of $B$, with the scalars represented by graphs and the old labels linear over that field. Existence follows from [the field extension construction](LIFTING.md#2-a-field-extension-at-the-level-of-ranks), starting with $B$. For any scalar transcendental over $B$ the ranks of all expressions of that one scalar over the old labels agree with those for $U$ by [the coefficient rank formula](VARIABLE.md#2-a-coefficient-calculation-without-conjugators). Similarly, two algebraically independent scalars have the same joint ranks after any change to another algebraically independent pair. These observations also apply on each old central event, since that restriction uses an old parameter. We write $W$ for the vectors in the auxiliary realization during this calculation.

## 2. A common value and its $d$ preimages

Let $u$ be transcendental over $B$, and take all roots $t_1,\ldots,t_d$ of $p(t)-u q(t)$ in an algebraic closure of $B(u)$. They are distinct, each transcendental over $B$, and $f(t_j)=u$. In fact the polynomial has degree $d$, no root of $q$ can be a root, and a repeated root would be a root of the nonzero polynomial $p'q-pq'$ over $B$ in characteristic zero. Such a root could not have value $u$.

Take $s_1,\ldots,s_d$ algebraically independent over that algebraic closure. Put
$$
  k=r(R(t_j)\cap\Gamma_u),\qquad a=r(R(t_j)),\qquad
  b=r(R(s_i)\cap\Gamma_u).
$$
These ranks do not depend on the individual indices. Here $\Gamma_u$ denotes the graph of multiplication by $u$. In particular $k$ is the desired agreement rank $r(R(U)\cap\Gamma_f)$. At $s_i$ the intersection with the graph of $f(s_i)$ has rank $k$ and is disjoint from the intersection with $\Gamma_u$ since $u-f(s_i)\ne0$. Thus
$$
                             b+k\le a .                           \tag{4}
$$
The key estimate is
$$
                          \boxed{\,d(k-b)\le h.\,}                 \tag{5}
$$

For each $j$ impose $(x_j,u x_j,e_j,t_j e_j)\in L$. The projection onto the list of $x_j$ has rank $dk$. Add the single constraint $\sum_j e_j=0$ in $h$ coordinates. The projection to the $x_j$ now has rank at least $dk-h$, by rank-nullity before projecting and contraction under projection.

For each $i$, take the sum of these four-block tuples with coefficients $1/(s_i-t_j)$. It belongs to $L$ by linearity over the auxiliary field. The fourth block is $s_i$ times the third, since
$$
      \sum_j\frac{t_j e_j}{s_i-t_j}
           =s_i\sum_j\frac{e_j}{s_i-t_j}-\sum_j e_j .
$$
Thus $x_i'=\sum_j x_j/(s_i-t_j)$ satisfies $(x_i',u x_i')\in R(s_i)$. These $d$ constraints bound the rank of the list of $x_i'$ by $db$. The Cauchy matrix $(1/(s_i-t_j))_{ij}$ is invertible. Indeed a scalar dependence of the columns gives a rational function with these simple poles whose numerator has degree below $d$ and vanishes at the $d$ distinct $s_i$. Its residues all vanish. Invertibility on tuples gives $dk-h\le db$, proving (5).

Combining (4) and (5) gives $2k\le a+h/d$. Also $k\le\min(a,1)$. Since $\rho=1+a-2k$, these are precisely the lower bounds in (2).

## 3. Single-valued relations and total maps

If $R(U)$ is single-valued, so is $R(s_i)$ by the zero vertical rank test. In this case $b=0$. Indeed for each rational $c$ the pair $s_i,u+c$ is algebraically independent over $B$, so $R(s_i)$ agrees with multiplication by $u+c$ on a subspace of rank $b$. These are eigenspaces for the partial linear map obtained by subtracting $u$ from $R(s_i)$. Finite lists for distinct $c$ sum directly. To see this, any dependence can be acted on by that map and one multiple of the original dependence subtracted to shorten the list. This uses only the restriction to the invariant span of those eigenspaces. Their sum has rank at most one, so $b=0$. Now (5) gives $k\le h/d$ and hence the lower bound for total operators in (1).

## 4. Attaining the bounds

Choose old complementary summands of constant profiles $w'$ and $1-w'$, where $0\le w'\le w$. Call the first one $E$. The graph of $f(U)$ on $E$ can be constructed with $h$ uses. Take $v\in E$, require variables $y_0=v,y_1,\ldots,y_d\in E$ with $y_{i+1}=Uy_i$, then read out
$$
                        x=\sum_i q_i y_i,\qquad y=\sum_i p_i y_i .
$$
This gives the desired partial graph since $q(U)$ is bijective on $E$. Although there are $d$ equations, the list of inputs lies in $E^d$, of local rank $dw'\le h$. By [old comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber) there is an old injection from $E^d$ into $W^h$ with old inverse on its image. Apply the $h$ copies of $U$ to that encoded list and decode the result to the list of outputs. The encoding commutes with $U$ by preservation of its old graph. This uses only $h$ occurrences. For $w'=0$ the zero subspace needs no new graph.

Taking $w'=w$ gives the unrestricted minimum in (1). For the total-map minimum extend this partial map by zero on the complementary summand. The difference has rank exactly $1-w$ since $f(U)$ is a unit respecting both summands.

For (2) take $w'=\min(a,2-a,h/d)$. Split off a further disjoint complementary summand of profile $(a-w')/2$, possible since $a+w'\le2$. Add to the partial graph the full square on that summand. The resulting relation has rank $a$ and agreement rank $w'+(a-w')/2$, attaining the lower bound.

## 5. Exact separation between three coefficient rings

Let $X$ denote the chamber. The center after adjoining the shear and completing is $L^0(X;B(t))$ by [the enlarged center theorem](ENLARGED-CENTER.md). Put $S=A\otimes_B B(t)$, let $P$ be the graph algebra of the finite terms over the old diagram and $U$, and let $C$ be the graph algebra after rank completion. These are nested rings of operators. The centers have a particularly transparent description.
$$
\begin{aligned}
 Z(S)&=\{f_x:\ \{f_x\}\text{ lies a.e. in a finite-dimensional }B
                        \text{-subspace of }B(t)\},\\
 Z(P)&=\{f_x:\operatorname*{ess\,sup}_x \deg f_x<\infty\},\\
 Z(C)&=L^0(X;B(t)).
\end{aligned}                                                       \tag{6}
$$
All three rows refer to measurable functions modulo null sets. Constants have degree zero. The exact occurrence cost of the graph in the middle row is the essential supremum of the degrees. More generally for a prescribed measurable $f_x$ the two minima in (1) both equal
$$
                   \int_X\left(1-\frac{h}{\deg f_x}\right)_+\,d\mu(x)
                                                                    \tag{7}
$$
where the integrand is defined to be zero at degree zero.

Indeed every $S$-element is a finite sum $\sum_j a_j w_j$ with $a_j\in A$ and $w_j$ independent over $B$ in $B(t)$. If it commutes with $A$, the $a_j$ belong to $Z(A)$ by [faithfulness of the tensor algebra](NONAMBIENT.md#5-all-finite-predicates-are-intersections-of-row-kernels). This proves the first row. Elements central in $P$ commute with $A$, so they belong to $L^0(X;B(t))$ by the enlarged center theorem. Conversely any member of $P$ in that ring is central. The lower bounds follow on each of the countably many events where $f_x$ is fixed.

For the upper bounds one must use one finite expression even if the degrees are unbounded. Use the width-$h$ construction of Section 4 separately at every value with the same input and output sorts. Convert each to (3), padding unused inputs by zero. Paste the old labels $L$ across the countably many old central events. This gives **one old label**, by completion of the old diagram. The term (3) now gives the prescribed construction on each event by central restriction. This proves (7) and the second row of (6).

Both inclusions are strict. On disjoint events of positive measure partitioning $X$, take $f_j=1/(t-j)$ for the first separation, using linear independence by residues. For the second take $f_j=t^j$. The latter is nevertheless an [intersection of finite graph conditions](QUOTIENT.md), since one may impose the correct graph equation separately on each event.
