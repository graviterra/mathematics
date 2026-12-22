# Two numerical profiles classify complete realizations

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Assume the complement hypothesis and conventions of [the module description](MODULES.md), and suppose $D_2$ is separable. Thus $A$ is a separable complete regular rank algebra. We consider faithful complete realizations $V$, including literal intersections. Here is a classification using only the algebra $A$ and two numerical invariants. It does not require the identification of the center or the local simple factors.

For each nonzero central idempotent $z\in A$, let
$$
 \begin{aligned}
     \kappa_V(z)&=\operatorname{dens}(zV),\\
     m_V(z)&=\sup\left\{\sum_{j=1}^n \ell(p_j):
              \bigoplus_{j=1}^n A p_j\ \text{embeds over } A\text{ into }zV,\
              p_j^2=p_j\right\}.
 \end{aligned} \tag{1}
$$
Density means the least cardinality of a dense subset in the support metric. These densities are infinite since all nonzero modules are rational vector spaces with separated metric. Put $m_V(0)=0$. We do not divide $m_V(z)$ by $\ell(z)$.

**Theorem.** For two such realizations $V,U$, an $A$-linear injection $V\to U$ exists if and only if both profiles of $V$ are at most the corresponding profiles of $U$ at every nonzero central idempotent. They are isomorphic on all completed predicates if and only if both profiles agree. A prescribed separate action on vectors of a relabeling group is not included in this isomorphism condition.

**Field consequence.** Suppose also that every distinguished summand divides into arbitrarily many equivalent pieces, as proved [for the seven readings](DIVISIBILITY.md). Put
$$
              \kappa_*(V)=\min_{0\ne z=z^2\in Z(A)}\kappa_V(z).
$$
For any field $K$ of characteristic zero,
$$
   \boxed{\quad K\ \text{embeds unitally in } E_D(V)
                        \quad\Longleftrightarrow\quad
                            |K|\le\kappa_*(V).\quad}              \tag{2}
$$
The same statement holds for arbitrary characteristic-zero division rings whenever $\kappa_*(V)$ is uncountable, without the divisibility hypothesis. No commutativity of the ring is needed in that case.

## 1. Counting cyclic summands

By the module description take
$$
                    V=\widehat{\bigoplus}_{i\in I} Ae_i,\qquad e_i\ne0.
$$
For a central projection $z$, multiplication by $z$ is a contractive projection, so $zV$ has the same description with idempotents $z e_i$, dropping the zeros. We claim
$$
 \begin{aligned}
   \kappa_V(z)&=\max\big(\aleph_0,\ |\{i:z e_i\ne0\}|\big) \qquad(z\ne0),\\
   m_V(z)&=\sum_{i\in I}\ell(z e_i).
 \end{aligned}                                                   \tag{3}
$$
The sum means the supremum of finite partial sums. For the density upper bound use separability of $A$ and finite supports. For the lower bound the generators of size at least $1/n$ in distinct coordinates have pairwise distance at least $1/n$. Use the countable union over $n\ge1$.

For the second formula one inequality follows by taking finite lists of the displayed summands. To prove the other, write $f_i=ze_i$ and take an injection from $\bigoplus_{j=1}^n A p_j$. Let $b_{ji}\in p_j A f_i$ be the coordinates of the image of the $j$th generator $p_j$. Write $p=\operatorname{diag}(p_1,\dots,p_n)$, and regard each column $B_i=(b_{ji})_{j=1}^n$ as an $A$-matrix $W\to W^n$. Then
$$
                     \bigvee_{i\in I}\operatorname{im} B_i
                                    =\operatorname{im}p.
$$
Otherwise inside $\operatorname{im}p$ project onto a nonzero complement of this join, extending by zero on the kernel of $p$. A nonzero row $a=ap$ of the resulting matrix kills every $B_i$. Its entries give a nonzero element of the finite direct sum mapped to zero, a contradiction. Now $\ell(B_i)\le\ell(f_i)$ since $B_i=B_i f_i$. Rank subadditivity and continuity of joins give the claim.

Central idempotents form a complete Boolean algebra here. For any family take the join of their images and project onto it. This subspace is $A$-invariant, so its projection $z$ satisfies $(1-z)Az=0$. Then $zA(1-z)=0$ by regularity, applying $u=uvu$ to an element of the latter corner. Thus $z$ is the central join. The same construction with $\bigvee_{a\in A}\operatorname{im}(ap)$ gives the least central idempotent $c(p)$ with $c(p)p=p$. In particular
$$
                         p A f=0\quad\Longrightarrow\quad c(p)f=0
 \tag{4}
$$
for idempotents $p,f$. Indeed $p$ kills the whole join defining $c(f)$, hence $c(p)\le1-c(f)$. Strict finite rank makes every disjoint family of nonzero central idempotents countable.

## 2. Matching one cyclic submodule

We prove that a single $Ap$ embeds in $U=\widehat{\bigoplus}_{i\in I} A f_i$ whenever
$$
                         \ell(zp)\le m_U(z)
              \quad\text{for all central idempotents }z.              \tag{5}
$$
The argument keeps track of all unused target summands.

Write $q\le p$ for idempotents with $pq=qp=q$. If $b\in pAf_i$ has positive rank, choose an inner inverse $d\in f_i A p$ with $bdb=b$ and $dbd=d$. One can compress any inner inverse by $f_i$ and $p$, then replace it by $dbd$ to obtain both identities. Then $q=bd\le p$ and $h=db\le f_i$ are equivalent idempotents of rank $\ell(b)$. Right multiplication by $b$ gives an isomorphism $Aq\to Ah$ with inverse right multiplication by $d$. For every central $z$ we also have $\ell(zq)=\ell(zh)$ by restricting the equivalence.

Start with $p^{(0)}=p$ and $f_i^{(0)}=f_i$. At each step take a positive-rank element of some $p^{(n)} A f_i^{(n)}$ of rank exceeding half the supremum over all these elements, if the supremum is positive. Split off the corresponding $q_n,h_n$ and subtract them from the respective residual idempotents, leaving the other target idempotents unchanged. If no step is possible the process stops. The ranks removed add to at most $\ell(p)$. Thus in the infinite case all residual idempotents converge in rank, to $p'$ and $f_i'$ respectively. They are below their predecessors by continuity. We have
$$
                              p' A f_i'=0
                        \quad\text{for every }i .
$$
Otherwise a positive rank in one of these corners is available throughout the process, in contradiction with summability and the half-supremum choice.

If $p'\ne0$ put $z=c(p')$. By (4), $z f_i'=0$ for all $i$. Summing the removed ranks gives
$$
       m_U(z)=\sum_i\ell(z f_i)=\sum_n\ell(z h_n)
                    =\sum_n\ell(z q_n)=\ell(zp)-\ell(p') ,
$$
contradicting (5). Hence $p'=0$.

The matched pieces identify $Ap$ with a closed direct summand of $U$. In detail the finite sums of $A q_n$ are algebraically direct and dense in $Ap$ because $p-\sum_{n<k}q_n$ tends to zero. For each target coordinate its matched pieces together with $A f_i'$ have direct sum dense in $A f_i$ by the same convergence. First identify the finite pieces by the above isomorphisms, then extend by isometry to the completions. This leaves a complementary target $\widehat{\bigoplus}_i A f_i'$ with profile
$$
                    m_{\rm remaining}(z)=m_U(z)-\ell(zp),
 \tag{6}
$$
using $\infty-a=\infty$ for finite $a$.

When $V$ is separable, (3) gives a finite or countable list of its cyclic summands. Under the $m$ inequalities, match them one at a time by (5) and (6). At each finite step the remaining inequalities still hold. This embeds the algebraic direct sum isometrically, and therefore extends to an embedding $V\to U$.

## 3. Uncountable homogeneous pieces are free after completion

Suppose for the moment that $\kappa_V(z)=\kappa$ for all $z\ne0$ central, with $\kappa$ uncountable. Then
$$
                              V\simeq\widehat{A^{(\kappa)}}.
 \tag{7}
$$
To prove this, first delete fewer than $\kappa$ indices from the cyclic decomposition. The remaining target $U$ still has $\kappa$ summands meeting each nonzero $z$, by (3). Since each meeting summand contributes a strictly positive real number, $m_U(z)=\infty$ for every such $z$. Use Section 2 with $p=1$ to obtain a free cyclic submodule in this target. In fact it is contained in countably many coordinates, since the image of its generator is, by [the tail formula](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families).

Choose such a submodule successively $\kappa$ times, each time deleting all the coordinates used so far. Before step $\alpha<\kappa$ at most $\aleph_0\cdot|\alpha|<\kappa$ indices have been deleted, also for singular $\kappa$. The resulting free cyclic submodules are independent by their disjoint coordinates. Formula (7) follows from the absorption argument in (11) of the module description.

More generally a countable partition by nonzero central idempotents can be chosen on which the density is homogeneous. Indeed below any nonzero central $z$, choose a nonzero $u\le z$ of least possible density on $uV$. Every nonzero central subpiece has the same density, by minimality and monotonicity. A maximal disjoint collection of homogeneous pieces is countable and has join one. For two modules take a common refinement of such partitions. On a central piece $z$ all the arguments apply to $zA$ with identity $z$. The metric on that corner need not be renormalized, since a fixed positive rescaling has no effect on completeness or density.

For a partition $(z_j)$ as above, $V$ is the product of $z_jV$ via its coordinate projections. Every list is pasted by limits of finite sums, as any element of $(1-\sum_{j\le n}z_j)V$ has size at most $\ell(1-\sum_{j\le n} z_j)\to0$. The same inequality gives uniqueness. Thus the central constructions assemble to $A$-linear maps and isomorphisms on all of $V$.

## 4. The embedding and isomorphism assertions

An injection is isometric and restricts to an injection on each central part. Hence it implies the two inequalities in (1), using monotonicity of density for metric subspaces and the definition of $m$.

Conversely take the common homogeneous partition. On any piece where $V$ is separable use the matching argument of Section 2. On a piece where $V$ has uncountable density the target there has at least that density, and both sides are free after completion by (7). An injection of the corresponding basis sets gives the embedding. Paste these maps over the central partition.

To see that inequalities in both directions suffice for isomorphism, let $f:V\to U$, $g:U\to V$ be injections and put $U'=g(U)$ and $h=gf$. Split $V=U'\oplus W'$ by [closed complements](MODULES.md#4-splitting-and-the-endomorphism-algebra). The submodules $h^n W'$ are algebraically independent, since $hV\subseteq U'$ and $h$ is injective. Let $X$ be the closure of their algebraic sum. Then
$$
                              X=W'\oplus hX
$$
because $h$ is isometric and $hX$ is closed in $U'$. Choose a closed complement $Y$ to $hX$ in $U'$. Now $V=X\oplus Y$ and $U'=hX\oplus Y$. The map acting by $h$ on $X$ and by the identity on $Y$ gives $V\simeq U'\simeq U$. The equivalence between $A$-linear isomorphisms and isomorphisms respecting the distinguished labels was proved in [the module description](MODULES.md#2-the-metric-and-the-exact-representation-theorem). This completes the classification.

## 5. Exact size of invisible fields

Every unital division ring in $E_D(V)$ restricts to a unital action on each nonzero $zV$, since the operators are $A$-linear. Its distinct elements have invertible differences even on this summand. Evaluating at a nonzero vector produces a separated set, and hence its cardinality is at most $\kappa_V(z)$. This proves the upper bound in (2).

For the lower bound, on a separable piece the hypothesis forces $K$ countable. Use the [matrix rank completion and countable field embedding](MODULES.md#6-universal-actions-by-the-matrix-rank-completion). One may apply the action on $V$ itself and then restrict, since it is $A$-linear. On an uncountable homogeneous piece of density $\kappa\ge|K|$ use (7), with $A$ replaced by the corresponding central corner $A'$. The algebraic module
$$
                     A'\otimes_{\mathbb Q} K^{(\kappa)}
$$
is free of rank $\kappa$ over $A'$, because $\dim_{\mathbb Q}K\le\kappa$. Left multiplication on $K$ gives an $A'$-linear action on this module. Extend to the completion by contractivity. This construction also works for a division ring over $\mathbb Q$. Pasting gives the required action and proves (2).

In particular every infinite cardinal $\lambda$ occurs as the exact maximum possible size of a characteristic-zero field in the completed-predicate endomorphism algebra of a single realization. Take $V=\widehat{A^{(\lambda)}}$. Every nonzero central restriction has density $\lambda$ by (3), and there are fields of that cardinality, for instance a rational function field on $\lambda$ variables. If genuine relabeling maps are desired, act coordinatewise by the algebra automorphisms on $A$. For $\aleph_0\le\lambda\le\mathfrak c$ these examples in the seven-reading case all have rational Hamel dimension $\mathfrak c$. They contain a copy of $A$, and their cardinalities are at most $\mathfrak c$ by the bound on density and the use of sequences for completion.

**Scope.** Equality of the two profiles characterizes isomorphism of the completed interpretations. Different profiles can still give isomorphic systems of input cuts. In particular the field bound here concerns $E_D$, and it does not apply automatically to endomorphisms constrained only on the input cuts.
