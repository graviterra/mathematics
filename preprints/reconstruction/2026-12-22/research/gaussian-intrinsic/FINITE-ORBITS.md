# Unary differences suffice for the spectral test

**Graviterra · Gaussian flags and reconstruction · Written proof**

Assume the [module description](MODULES.md) and divisibility into equivalent pieces of every distinguished summand. Let $V$ be a faithful complete realization, including literal intersections. Suppose $U\in E_D(V)$ satisfies the purely unary condition
$$
                 U-a\text{ is bijective on }V\quad(a\in A).         \tag{S}
$$
This condition is implied by the generic rank law, through rational interpolation on $tI-a$ and strict rank. It makes no reference to new supports or to powers $V^n$.

We show that no nonzero central part of $V$ is separable. Together with [the arbitrary-cardinality argument](LARGE.md), this removes the matrix amplification from the existence criterion of [the spectral theorem](RESOLVENT.md). There is no claim that the given $U$ itself has the generic rank law.

In fact Section 4 shows that the test only needs
$$
         Ux\notin Ax\quad(x\ne0),\qquad (U-S)V=V
$$
for the single fixed old dyadic shift $S$. The first condition means precisely that $U-a$ is injective for every $a\in A$. Its geometric meaning is that a nonzero vector and its image can never lie together on any distinguished total graph.

## 1. Central polynomials in a corner

Let $e\in A$ be a nonzero idempotent and $Q(t)=e t^n+\sum_{i<n} c_i t^i$ a monic polynomial with coefficients in the **center** of $eAe$. Then $Q(U)$ is bijective on $eV$. For $n=0$ this is immediate. Otherwise split $e$ into $n$ equivalent summands and use matrix units to identify $eV$ with $(hV)^n$ for the first diagonal idempotent $h$. These units commute with $U$ and all the $c_i$. Hence $U$ acts diagonally and each $c_i$ acts by the same restriction in each slot. The companion operator
$$
        (v_0,\ldots,v_{n-1})\longmapsto
        (v_1,\ldots,v_{n-1},-\textstyle\sum_{i<n} c_i v_i)
$$
is a single old operator in $eAe$ in these coordinates. Its difference from $U$ is bijective on $eV$ by (S), since that difference commutes with $e$. Successively solving the first $n-1$ equations expresses $v_i$ as $U^i v_0$ plus known terms. The remaining equation is $Q(U)v_0$ equal to an arbitrary prescribed value in $hV$. Thus $Q(U)$ is bijective on $hV$ and hence on $eV$.

## 2. A stationary vector of high orbit rank

Write $m(X)$ for the supremum of $\sum_i\ell(e_i)$ over finite direct sums of cyclic modules $Ae_i$ embedding into $X$. Here only finitely generated $X$ are needed. They split as finite sums by adjoining generators successively using cyclic splitting. For an injection from a finite sum of cyclic modules to another, represent the map by right matrix multiplication on rows, with the entries compressed by the respective idempotents on both sides. The matrix image on columns must be the whole distinguished source projection, since a row from a nonzero complement would contradict injectivity. This bounds the source sum by the target sum. Hence the displayed supremum is the sum of the ranks in any such finite decomposition, and is additive under finite direct sums. Consequently dimensions add under $A$-linear maps between finitely generated modules, using the closed image and splitting assertions of [the module description](MODULES.md#4-splitting-and-the-endomorphism-algebra). Finite generation is preserved by taking images and direct summands.

Let $p$ be an idempotent and $d\ge1$ with the property that $d$ copies of $Ap$ are isomorphic to $A$. This holds for the dyadic levels of the odometer used in [the resolvent construction](LARGE.md#3-a-single-resolvent-separates-arbitrary-sequences). For every $x\in pV$ consider
$$
     T_x:(Ap)^d\longrightarrow V,\qquad
               (b_i)_{0\le i<d}\longmapsto \sum_{i<d} b_i U^i x .
$$
This is $A$-linear. Its image has dimension
$$
             f(x)=m(\operatorname{im}T_x)
                  =r(\sigma_D(x,Ux,\ldots,U^{d-1}x))
                  =s_d(x)\le1 .                                   \tag{1}
$$
Indeed a row kills the tuple exactly when it kills its old support $R$. Take a distinguished projection $e$ onto $R$ within the product of $d$ copies of $\operatorname{im}p$, extended by zero on the complementary kernel. The image of $T_x$ is isomorphic to the left module of rows $A^{1\times d}e$. Its dimension is $r(R)$. To see this, split $R$ successively by projection onto each coordinate and the kernel of that projection. Each step gives a distinguished isomorphism to the direct sum of the unary projected image and the remaining kernel, by distinguished complements. The induced maps by precomposition identify the row module with a finite sum of cyclic left ideals of these unary ranks. Their sum is $r(R)$ by rank-nullity. This proves (1). It also gives $|f(x)-f(y)|\le d|x-y|$ by subadditivity of support ranks and the isometry of $U$.

For $x,y\in pV$, $K=\ker T_x$ and $Y=\operatorname{im}T_x$, we have
$$
      \sup_{q\in\mathbb Q} f(x+qy)\ \ge\
                      f(x)+m\big((Y+T_y K)/Y\big).
 \tag{2}
$$
The quotient means a closed complement to $Y$ in the sum. This is the [pencil rank increase](COMPLEMENTS.md#2-a-rank-increase) with the present additive dimension. For detail one may restrict the target to $\operatorname{im}T_x+\operatorname{im}T_y$, of dimension at most two, since both maps have closed images and the sum is another such image. Polynomial list multiplication by $T_x+tT_y$ on lists of length $n$ has image of dimension at least $n f(x)+(n-1)m((Y+T_y K)/Y)$, filtering by consecutive output positions and setting earlier outputs to zero. Position zero covers $Y$, and later positions before the last cover $Y+T_yK$ by using members of $K$ in the preceding input. Evaluation at $n$ distinct rational points loses at most two units of dimension by the top-coefficient test and gives an image of dimension at most $n\sup_q f(x+qy)$ by Vandermonde inversion. Division by $n$ proves (2).


There exists $x\in pV$ for which
$$
                 f(x')< f(x)+|x'-x|/(2d)
                          \quad\text{for all }x'\ne x .
 \tag{3}
$$
Here is the direct completeness argument. Starting at any $x_0$, let $B_n$ be the closed set of $w$ such that $f(w)\ge f(x_n)+|w-x_n|/(2d)$. Take $x_{n+1}\in B_n$ with $f(x_{n+1})$ within $2^{-n}$ of the supremum on $B_n$. These sets are nested by the triangle inequality. The sum of the successive distances is at most $2d$ by telescoping. The limit $x$ lies in every $B_n$ and $f(x)=\lim_n\sup_{B_n}f$. Any $x'$ violating (3) belongs to every $B_n$ by the triangle inequality and exceeds this limit in value, which is impossible.

For this $x$, in fact $T_y K\subseteq Y$ for all $y\in pV$. Otherwise project $V$ onto a closed complement of $Y$ by $\pi$, and take $b=(b_i)\in K$ with $v=\pi T_y b\ne0$. Choose a distinguished projection $q$ onto the old support of $v$. Let $t\in pAp$ be a projection onto a complement in $\operatorname{im}p$ of the common kernel there of the $q b_i$, extended by zero on $\ker p$. Thus
$$
                  q b_i t=q b_i,\qquad \ell(t)\le d\,|v|.
$$
As $U$ commutes with $t$ and $\pi$ is $A$-linear, $q\pi T_{ty} b=v$. The $A$-submodule $\pi T_{ty} K$ therefore contains the whole cyclic module $Av$ of dimension $|v|$. By (2) there is a rational $s$ with $f(x+sty)>f(x)+|v|/2$, while $|sty|\le\ell(t)\le d|v|$. This contradicts (3).


Let $z$ be the largest central idempotent with $zV\subseteq Y$. It exists since finite joins retain this property and the full join is a rank limit, with $Y$ closed. We claim $(1-z)K=0$. Otherwise a nonzero row in this submodule supplies a nonzero polynomial with coefficients in $(1-z)A$ whose evaluation on $V$ has image in $Y$, using $b_i p=b_i$ and $T_yK\subseteq Y$. Such polynomials form a two-sided ideal of $((1-z)A)[t]$ with central variable, since $Y$ is an $A$-module for left multiplication, and right multiplication merely changes the input for constant factors and for the variable. For left multiplication by the variable one uses that it is central in this polynomial ring. Choose a nonzero member of least degree and multiply by an inner inverse of its leading coefficient, then compress to the resulting nonzero leading idempotent $e\le1-z$. This leaves the degree unchanged. Its commutator with any constant in $eAe$ has strictly smaller degree and is therefore zero. Its coefficients are central in $eAe$. By Section 1 the evaluation is onto $eV$. Hence $eV\subseteq Y$. Since $Y$ is a closed submodule, $c(e)V\subseteq Y$ for the central carrier of $e$. In fact the rank closure of $AeA$ is $Ac(e)$ by the left ideal lemma, as the common kernel of $eA$ is the complementary central piece. To verify this last statement, that kernel is invariant under $A$, hence its projection is central by regularity, and it is the largest central piece annihilated by $e$. This contradicts maximality of $z$.


Because $T_x$ is injective on $(1-z)(Ap)^d$, while $zY=zV$, this proves
$$
        s_d(x)=m(zV)+1-\ell(z)\ \ge\ |v_0|
                   \quad\text{for every }v_0\in V .                \tag{4}
$$
Indeed $m(zV)\ge|zv_0|$ by the cyclic module of that vector and $|(1-z)v_0|\le1-\ell(z)$. In fact $x$ maximizes $s_d$ by this same formula before the inequality. Any other $T_{x'}$ on the $z$ part has image dimension at most $m(zV)$, and on the complementary part the source has dimension $1-\ell(z)$.

## 3. Failure of the separable case

Fix a nonzero $v_0$. Take the dyadic shift $S\in A$ of [the resolvent construction](RESOLVENT.md#3-one-old-map-forces-a-discontinuous-inverse), and at any level $d=2^n$ take $p$ its first diagonal projection. Thus $S^i p S^{-i}$ for $0\le i<d$ are the $d$ equivalent diagonal projections. Choose $x$ as in (4). Put
$$
           y_d=\sum_{i=0}^{d-1} S^{d-1-i}U^i x .
$$
The tuple of these iterates of $x$ is carried to $y_d$ by an old matrix with old inverse on that product, obtained by projecting onto the corresponding levels and undoing the shifts. Therefore $|y_d|=s_d(x)\ge|v_0|$. On the other hand
$$
           |(U-S)y_d|=|U^d x-S^d x|\le2/d
$$
by the telescoping identity and $|x|\le1/d$. Thus $U-S$ is a continuous additive bijection with discontinuous inverse. The [metric group lemma](RESOLVENT.md#1-a-density-lemma-for-metric-groups) implies density at least continuum. The same argument works on any nonzero central part, since (S) holds on it by extending corner elements by zero. This proves the assertion.

## 4. Only the shift needs surjectivity

It even suffices here that every $U-a$ be injective and that $U-S$ be surjective. Section 1 still gives injectivity of each central monic corner polynomial by the homogeneous companion recurrence. In Section 2 we used surjectivity of such a polynomial to conclude $c(e)V\subseteq Y$. Here is a replacement.

Write $c=c(e)$ and $R=Q(U)|_{eV}$. This is an injective $eAe$-linear map into $eY$. Define
$$
       H\left(\sum_i a_i v_i\right)=\sum_i a_i Rv_i,
          \qquad a_i\in A,\quad v_i\in eV .
$$
To check it, test both sides by all rows $eb$ with $b\in A$. Then $eb\sum_i a_i Rv_i=R(eb\sum_i a_i v_i)$ by corner linearity. Both sums belong to $cV$. On this part the rows $eb$ separate vectors, since $c$ belongs to the rank closure of $AeA$ and old operator evaluation on a fixed vector is continuous in rank. This proves well-definedness and injectivity. The map is $A$-linear and thus isometric. Its domain is dense in $cV$ by the same approximation of $c$. It extends to an injection of $cV$ into the closed submodule $cY\subseteq cV$. Since $cY$ is finitely generated, its closed submodules are finitely generated by splitting. Hence $cV$ is finitely generated as well. The two opposite injections now force the same finite dimension, and the inclusion must be equality by strict positivity on nonzero cyclic submodules. Thus $cV\subseteq Y$ as needed.

Section 3 uses surjectivity only of $U-S$. In the [arbitrary-cardinality argument](LARGE.md) use the same dyadic shift, restricted to each central part. Section 1 there uses only central monic injectivity. In its Section 3 use $U^i q_i y=S^i w$ in place of negative powers of $U$. Multiplying these equations by $U^{d-1-i}$ recovers the forward list of $w$ in reversed order from the projections of $U^{d-1}y$, followed by the indicated inverse shifts. Common forward iteration preserves every old support since an injective $A$-linear map reflects membership in every projection image. This proves the same density bound. All these conditions restrict to central parts by commutation with their projections.
