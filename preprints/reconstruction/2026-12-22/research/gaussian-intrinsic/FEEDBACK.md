# Exact total-map budgets for two blocks with disjoint poles

**Graviterra · Gaussian flags and quantitative reconstruction · Written proof**

Use the [one-graph cost model](DEGREE.md), with all completed old parameters free. Consider
$$
             F(t)=\operatorname{diag}(t I_r,f(t) I_m),
             \qquad f=p/q\in B(t),\qquad
             d=\deg q\ge\deg p ,
$$
with $p,q$ coprime and $f$ nonconstant. Here $r,m\ge1$ and $B$ is the old coefficient field. In particular $f$ is regular at infinity. The two blocks have disjoint pole sets. Write $K_h$ for the maximum agreement rank $\operatorname{rk}(\Gamma_T\cap\Gamma_{F(U)})$ among **total** operators $T$ with graph of cost at most $h$, a nonnegative integer. We use $\operatorname{rk}$ for the rank throughout to distinguish it from the block size $r$.

**Theorem.** If $d\ge2$, then
$$
       \boxed{\quad K_h=\min(r,h)+
                    \min\left(m,\frac{|r-h|}{d}\right).\quad}      \tag{1}
$$
If $d=1$, then
$$
        \boxed{\quad K_h=\min\left(r+m,\ h+\min(r,m),\quad
                                  \frac{r+m+h}{2}\right).\quad}   \tag{2}
$$
The minimum operator rank error is $r+m-K_h$. The same results hold with ranks normalized on any positive old central event.

For instance $\operatorname{diag}(U,1/U^2)$ has optimal total-map error $3/2$ with no use of $U$, then $1$, $1/2$, $0$ at budgets one, two, three. In contrast [the simultaneous pole bound](POLE-BUDGETS.md) at budget zero only gives $1$, since the poles occur in separate blocks. The gain at budget zero comes from solving a linear equation in the first block when testing agreement with the second.

## 1. A dimension bound for pencils

Let $P_s=A-sB_0$ be a pencil on a distinguished domain $M$ of rank $l$ with scalar-linear maps over a field extension. Suppose the common kernel of $A,B_0$ is zero. Write $Z_s=\ker P_s$. Take two distinct parameters outside a finite list $a_1,\ldots,a_d$ of distinct parameters. Assume that at those two outside parameters the kernels have the same rank $v$. Then
$$
                  2v+\sum_{i=1}^d(\operatorname{rk}Z_{a_i}-v)
                                  \le l .                          \tag{3}
$$
Indeed start with the sum of the two outside kernels, which are disjoint by the common-kernel hypothesis. If $N$ is the sum of kernels already included and $a$ is new then $P_a N=B_0N$ by the distinctness of the parameters. For either outside parameter $s$ we have $P_s N\subseteq B_0N$. Thus
$$
     \operatorname{rk}(N\cap Z_a)=\operatorname{rk}N-\operatorname{rk}(B_0N)
                        \le\operatorname{rk}(N\cap Z_s)\le v .
$$
Adding the new kernels successively proves (3).

## 2. An independently varying value in the second block

In a ranked scalar extension use variables $s,u$ independent over $B$, another variable $s'$ independent of both, and all $d$ roots $a_i$ of $p(z)-u q(z)$. The roots are distinct and transcendental over $B$ by the argument in [the scalar theorem](DEGREE.md#2-a-common-value-and-its-d-preimages). The field extension and the rank invariance of finite tests at independent parameters are as in [the occurrence theorem](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters).

Take a competing total graph. Write the old presentation of $T(z)$ as
$$
         (x,X,y,Y,v,g)\in L,\qquad g=zv .
$$
Here $x,y$ are respectively the input and output in the first $r$ slots, $X,Y$ those in the last $m$ slots, and $v,g$ have $h$ slots each. Write $w$ for the generic rank of the witnesses over the zero input and output, namely $v$ with $(0,0,0,0,v,zv)\in L$. At every transcendental $z$ the map $T(z)$ is total and single-valued by the one-variable rank law. Intersecting $L$ with $g=zv$ loses at most $h$ rank, so
$$
                         \operatorname{rk}L\le r+m+w+h.           \tag{4}
$$

We will use the following elementary observation. If a total square map $D$ is given by a fixed expression over some independent parameters, an additional independent scalar $c$ makes $D-cI$ bijective. The kernels at $c+i$ for integers $i$ have equal rank by invariance under translations. Any finite list of these eigenspaces sums directly by applying $D-cI$ and eliminating one distinct eigenvalue at a time. Their ranks are therefore zero. Strictness and rank-nullity give the assertion.

Put $M=L\cap\{Y=u X\}$. The map $L\to V^m$ given by $Y-u X$ is onto. Indeed restrict to $g=sv$ and $x=0$, and use the preceding observation for $T_{22}(s)-uI$. Hence
$$
                        \operatorname{rk}M\le r+w+h .              \tag{5}
$$
On $M$ form the pencil
$$
                      P_z=(y-zx,\,g-zv).
$$
Its common kernel has $x=y=v=g=0$, and then $T_{22}(s)X=u X$ forces $X=Y=0$. Set
$$
       b=\operatorname{rk}\big(\Gamma_{T(s)}
                   \cap\Gamma_{\operatorname{diag}(s I_r,u I_m)}\big),
       \qquad
       k=\operatorname{rk}(\Gamma_T\cap\Gamma_{F(U)}).
$$
The pencil kernels at $s,s'$ have rank $b+w$. Those at all the $a_i$ have rank $k+w$, because $f(a_i)=u$ and each $a_i$ is transcendental over $B$. From (3) and (5) we conclude
$$
                       d k\le r+h+(d-2)b-w .                      \tag{6}
$$

We have $b\le\min(r,h)$. In fact $T_{22}(s)-uI$ is bijective, so $X$ is determined by $x$ under $Y=u X$, giving $b\le r$. Moreover $\ker P_s$ projects injectively to the $h$ slots $v$. If $v=0$ then $g=0$ also, so the tuple is a valid witness at $s'$ with $y=sx$ and $Y=u X$. For $T(s')$ the latter equation uniquely solves for $X$ given $x$, leaving a total square map $x\mapsto y$ defined over $s',u$ and old labels. By independence of $s$ its agreement with $s I_r$ is zero. All coordinates now vanish. This even proves $b+w\le h$.

Likewise $k\le m+h$. On the part of $\ker P_{a_i}$ with $X=0$, projection to $v$ is injective by the same argument, using $T_{11}(s')-a_i I$ since $a_i$ and $s'$ are independent. The remaining input $X$ has rank at most $m$. Together with $k\le r+m$, inequality (6) for $d\ge2$ proves the upper bound (1).

For $d=1$ we also have $k\le r+h$ by restricting instead to $x=0$ and using $T_{22}(s')-uI$. For the last bound in (2) use the [Cauchy comparison](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters) with one sender and one receiver at $s,s'$. For graphs the quantity there is exactly $\ell(T(s)-T(s'))$, since the one scalar Cauchy entry is invertible and preserves the graphs. Thus it is at most $h$. But $F(s)-F(s')$ is invertible and each of $T(s),T(s')$ differs from its corresponding target by rank $r+m-k$. The triangle inequality gives $r+m\le 2(r+m-k)+h$. This proves (2) from above.

## 3. Matching the bounds with old linear feedback

Scale both polynomials so that $q$ is monic. There are constants $\gamma$, a row $a$, a column $c$ and a $d\times d$ matrix $D$, all over $B$, such that
$$
                 f(t)=\gamma+a(t I_d-D)^{-1}c .
$$
Indeed write $q=t^d+\sum_{i<d}q_i t^i$ and take $D$ with superdiagonal ones, zero elsewhere in its first $d-1$ rows, and last row $(-q_0,\ldots,-q_{d-1})$. Take $c$ the last unit column. Then $(tI_d-D)(1,t,\ldots,t^{d-1})^{\mathsf T}=q(t)c$. Use $\gamma$ to cancel the degree $d$ coefficient of $p-\gamma q$ and use its remaining coefficients for $a$.

On $d$ first-block slots and one last-block slot use the old total map
$$
                    (x,X)\longmapsto (Dx+c X,\ a x+\gamma X).
$$
Agreement requires $(tI_d-D)x=c X$, which has exactly one solution for each $X$ and then automatically gives $a x+\gamma X=f(t)X$. Thus this old map gives rank one of agreement without any occurrence.

The construction scales to any real last-block rank $u_0\le m$ with $du_0$ available first-block rank. Indeed choose an old summand $E\subseteq V^m$ of constant profile $u_0$ and identify $E^d$ with part of the available first block by [old comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber). These old maps intertwine the scalar action. Apply the displayed construction to these slots, with zero on unused summands. Whenever we use actual copies of $U$ on other summands below, [packing](OCCURRENCE-FLAGS.md#4-packing-a-mixture) by old identifications implements them at total cost at most $h$ if their summed local ranks are at most $h$.

For $d\ge2$ and $h\le r$, match $h$ first-block slots exactly, then use the remaining $r-h$ first-block ranks in the old construction on $u_0=\min(m,(r-h)/d)$ last-block rank. For $h\ge r$ match the whole first block and spend $h-r$ to realize the scalar $f$ on last-block rank $\min(m,(h-r)/d)$ using its chain of length $d$. This attains (1).

For $d=1$, first pair $\min(r,m)$ slots, each pair giving one unit of agreement at zero cost. Spend up to $|r-m|$ occurrences on the excess slots, each giving one additional unit. With any remaining budget replace some old pairs by fully correct pairs, at cost two per additional unit. Fractional pairs are available by old splitting and packing. Stop at full agreement. This is exactly (2).

These are written arguments. The lower bound allows arbitrary old operator coefficients and arbitrary witnesses in a finite construction.
