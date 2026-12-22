# Classifying all operators with the finite observations of the shear

**Graviterra · Gaussian flags and reconstruction · Written theorem**

Fix the original complete Gaussian model $W$, the algebra $A$ of old graph labels, the shear $U$ and the group $G_D$ fixing every old predicate. Write $R=A[t]$ with $t$ central. An old endomorphism $T$ gives the left $R$-module $W_T$ where $t$ acts by $T$. A **finite test** may use arbitrary completed old labels and the graph of the one extra operator, with finitely many rational constructions. Write $D_0$ for this diagram for $U$. Its ranks are determined by [specialization](SPECIALIZATION.md).

This note classifies operators up to conjugacy by $G_D$. It builds on [the injective-envelope argument](INJECTIVE.md). Its main point is that the multiplicity missing from the finite tests is **itself classified by complete models of the old Gaussian geometry**.

## 1. The result and the hypotheses on intersections

For $T\in E_D(W)$ the following are equivalent.

1. Replacing $U$ by $T$ realizes $D_0$ faithfully with the same operations and ranks. Meets of families of finite tests whose infimum in the abstract **rank completion** belongs to $D_0$ are literal intersections. Cosets of finite tests with the finite intersection property in a fixed arity have a common point.
2. $W_T$ is injective and nonsingular over $R$. Nonsingular means that the annihilator of no nonzero vector is an essential left ideal. A submodule is essential if it meets every nonzero submodule nontrivially.
3. $W_T$ is isomorphic to an $R$-direct summand of $W_U$.
4. For some faithful complete old model $V$ of size at most $\mathfrak c=2^{\aleph_0}$,
   $$
                W_T\ \simeq\ E_R(R\otimes_A V).                    \tag{1}
   $$
   Here $E_R$ denotes an injective envelope, an injective essential extension.

The old isomorphism class of $V$ in (1) is **unique**. Every such $V$ occurs on the same underlying $W$. Two such operators are conjugate exactly when their corresponding $V$ are isomorphic on the old completed labels. In particular
$$
 \boxed{\quad
 \frac{\{\text{operators on }W\text{ satisfying 1}\}}{G_D\text{-conjugacy}}
 \quad\longleftrightarrow\quad
 \frac{\{\text{faithful complete old models of size }\le\mathfrak c\}}
      {\text{old label isomorphism}} .\quad}                        \tag{2}
$$
The shear corresponds to $V=W$. The regular model $V=A$ gives the counterexample with one essential free summand. Within (2) exactly the class corresponding to $W$ permits the graph in an enlargement with **complete label sorts**, by [the conjugacy theorem for enlarged diagrams](NONAMBIENT.md). The conditions in 1 are intentionally explicit. Equality of a list of numerical ranks alone would give no literal infinite intersections or coset solutions.

## 2. Positive growth is nonsingularity

Write $\ell$ for the rank on $A$ and put
$$
 s_n(T,x)=r_D\big(\sigma_D(x,Tx,\ldots,T^{n-1}x)\big),
 \qquad h_T(x)=\lim_n s_n(T,x)/n .
$$
By [the leading coefficient argument](INJECTIVE.md#2-growth-of-old-supports-and-essential-submodules), $s_n$ is the dimension of the $A$-module spanned by the displayed list, its successive increments decrease, and $h_T(x)>0$ implies the annihilator of $x$ misses some nonzero $Rp$ for an old idempotent $p$. In particular $Rp$ embeds into $Rx$.

Conversely, suppose the annihilator misses a nonzero left ideal. Take in that ideal a polynomial $f$ of degree $d$ with nonzero leading coefficient $a$. Choose a reflexive generalized inverse $b$ of $a$, so $p=ba$ is a nonzero idempotent. The map
$$
                         Rp\longrightarrow Rx,\qquad g\mapsto gbfx
$$
is injective. For $g\ne0$ its product with $bf$ has the same nonzero leading coefficient as $g$ and lies in the ideal. Restrict to polynomials of degree less than $n$. By old dimension comparison, $n\ell(p)\le s_{n+d}(T,x)$. Thus
$$
     \operatorname{ann}_R(x)\text{ is essential}
                        \quad\Longleftrightarrow\quad h_T(x)=0.   \tag{3}
$$
This identity uses only the old complete model and $A$-linearity.

## 3. From the finite tests to injectivity

Suppose 1. Labels of $D_0$ containing a nonzero $x$ have ranks bounded away from zero. Otherwise their meet in the rank completion is zero, which is a finite test, contradicting the intersection assumption. For the old support $P_n$ of the first $n$ iterates, the finite condition that a vector's first $n$ iterates belong to $P_n$ defines a label $Y_n$ containing $x$. The [independent-list estimate](VARIABLE.md#1-independent-coefficient-lists) transferred from $U$ gives $s_n(T,x)\ge n\,r(Y_n)$. Hence $h_T(x)>0$ and (3) gives nonsingularity.

For a polynomial matrix $M$ over $A$ the identity
$$
                 \operatorname{im}M(U)=\bigcap_{aM=0}\ker a(U)     \tag{4}
$$
holds for the formal polynomial rows $a$ by [the polynomial image theorem](INJECTIVE.md#1-polynomial-equations-detect-the-exact-image). Its left side is a finite term. Since the intersection is literal in the original model, it is also the abstract meet in the completion of $D_0$. Thus (4) holds on $W_T$ by 1. Given a homomorphism on a left ideal, the equations $p(T)v=f(p)$ for its elements are finitely solvable by (4) and all the finite left relations on the $p$. Their cosets have a common point by 1. The ideal extension argument in that same proof gives injectivity. This proves $1\Rightarrow2$.

## 4. The sum inside the envelope

Let $H$ be any module in 2. By (3) and maximality it has an essential submodule
$$
                F=\bigoplus_{i\in I}Rp_i,\qquad p_i^2=p_i\ne0,\quad
                         |I|\le\mathfrak c .                         \tag{5}
$$
Indeed a nonzero submodule disjoint from such a maximal sum supplies a further summand. The cardinal bound follows by choosing one nonzero element from each summand.

The [shear module](INJECTIVE.md#3-the-envelope-and-its-uniqueness) is injective and nonsingular and contains $R^{(\mathfrak c)}$. Embed $F$ in this free sum and extend to $H$ by injectivity of $W_U$. The kernel is zero by essentiality of $F$, and the embedding splits by injectivity of $H$. Thus $2\Rightarrow3$. Conversely an injective module's direct summands are injective, and nonsingularity passes to submodules.

The central carriers of the $p_i$ cover the chamber. Otherwise a nonzero central event $z$ kills $F$ but $zH\ne0$ by old faithfulness. This contradicts essentiality. Conversely any family (5) with that covering property gives an injective summand of $W_U$ containing $F$ essentially. Embed (5) in its free sum and use [the projection construction](INJECTIVE.md#4-a-summand-having-every-finite-rank-and-the-wrong-conjugacy-class). Explicitly, extend the projection on $F\oplus Y$ onto $F$, where $Y$ is maximal disjoint from $F$. The extension is idempotent because a map into a nonsingular module vanishing on an essential submodule is zero. Its image contains $F$ essentially. This also constructs the envelopes needed here without a general existence theorem.

On old labels the summand $H$ so obtained is complete, since the summand projection is $A$-linear and therefore continuous in the old norm. It is faithful. Indeed $\bigoplus_i Ap_i$ is faithful by coverage and [old local comparison](MULTIPLICITY.md#2-the-separable-part), so the same holds for $H$. All matrix differences $tI-a$ for $a\in M_n(A)$ are bijective there, as they commute with the repeated summand projection and are bijective on $W_U$. By [the unary criterion](UNARY.md), $H$ is isomorphic on old labels to $W$. This realizes the module on the required space.

Finally set $V=\widehat{\bigoplus}_i Ap_i$ with the old support metric. It has size at most $\mathfrak c$ by separability of $A$ and $\mathfrak c^{\aleph_0}=\mathfrak c$. It is faithful and complete by [the module theorem](MODULES.md). Then
$$
                 F\ \subseteq\ R\otimes_A V=V[t]
$$
is essential. For a nonzero polynomial in $V[t]$, approximate all its finitely many coefficients by elements of $\bigoplus_i Ap_i$ with sum of error norms less than the norm of one nonzero coefficient. Take an old projection $e$ onto the join of the old supports of the errors. It has rank at most that sum. Left multiplication by $1-e$ sends the polynomial into $F$ and does not kill it, because the indicated coefficient cannot be supported on $e$. This proves essentiality.

Consequently $H$ is an injective envelope of $V[t]$. Indeed the inclusion of $F$ extends to $V[t]$ by injectivity of $H$, and is injective by essentiality. Its image is essential since it contains $F$. Conversely start with any complete $V$ as in (1). The cyclic decomposition gives precisely such a family and hence the construction above. An isomorphism of essential submodules of injective modules extends to an isomorphism by the kernel and splitting argument. This proves the equivalence with 4 and the surjectivity in (2).

## 5. The observations on a summand

Suppose 3, identifying $W_T$ with a summand $H$ of $W_U$ by an old isomorphism. Every finite test splits across the summands. This follows first for old labels by the $A$-linear projections and for the new graph by commutation with $t$, then for intersections, sums and rational images and preimages. In particular witnesses can be projected to $H$. Arbitrary intersections whose completed meet belongs to $D_0$ remain literal by restriction. A consistent family of cosets on $H$ has a solution upstairs by [coset compactness](CONJUGACY.md#1-lifting-a-whole-table-isomorphism-to-vectors), hence on $H$ by projection.

Every nonzero finite label stays nonzero. Indeed it has an [old complement](NONAMBIENT.md#3-exact-transversality-by-old-maps). If the label vanished on $H$, that proper old complement would contain the whole corresponding power of $H$ by projecting decompositions, violating old faithfulness. A failed inclusion $P\nsubseteq Q$ is detected by the nonzero intersection of $P$ with an old complement of $P\cap Q$. Hence all failures of inclusion persist. Transport the ranks of $D_0$ onto the restrictions. This gives 1.

There is also a proof by polynomial matrices, recorded in [the finite coefficient argument](POLYNOMIAL.md), which dispenses with the old complement of an enlarged label in this step.

## 6. The two intrinsic multiplicities

It remains to verify injectivity in (2). For each nonzero old central event $z$, define two quantities directly on $H=W_T$.
$$
\begin{aligned}
 m_H^t(z)&=\sup\left\{\sum_{j=1}^n\ell(q_j):
           \bigoplus_{j=1}^n Rq_j\hookrightarrow zH,\quad q_j^2=q_j\in A\right\},\\
 \kappa_H^t(z)&=\max\left(\aleph_0,\sup\left\{|J|:
           \bigoplus_{j\in J} Rq_j\hookrightarrow zH,\quad 0\ne q_j^2=q_j\in A\right\}\right).
\end{aligned}
$$
The maps are $R$-linear. For (5) these satisfy
$$
 \boxed{\quad
      m_H^t(z)=\sum_i\ell(zp_i),\qquad
      \kappa_H^t(z)=\max(\aleph_0,|\{i:zp_i\ne0\}|).\quad}         \tag{6}
$$
The uncountable sum is the supremum of finite subsums. These are exactly the [two old profiles](EMBEDDINGS.md) of $V$ from Section 4. In particular they classify the conjugacy class even at singular uncountable cardinals within the size bound.

For the upper bounds, an essential submodule $I'\subseteq Rq$ with $0\ne q^2=q\in A$ contains an isomorphic copy of $Rp$ with $\ell(p)>\ell(q)-\epsilon$ for any $\epsilon>0$. Take all leading coefficients in $I'$ together with zero. They form a left ideal in $Aq$ by aligning polynomial degrees. Its rank closure is $Ae\subseteq Aq$ by the old left ideal theorem. If proper, take a nonzero direct complement $Af$ to $Ae$ in $Aq$. Then $Rf$ misses $I'$, impossible. Hence some leading coefficient $a$ has rank greater than $\ell(q)-\epsilon$. Write $g$ for the polynomial with leading coefficient $a$. For a reflexive generalized inverse $b$ of $a$, the map $Rp\to I'$ given by right multiplication by $bg$, with $p=ba$, is injective by its leading term and $\ell(p)=\ell(a)$.

Apply the observation to the intersection of each proposed $Rq_j$ with $zF$, essential in $zH$. Any finite list of the resulting submodules has its generator images in finitely many summands $Rzp_i$, indexed by $I_0$, and the degrees of the images are bounded by some $d$. Restrict to polynomial coefficients in degrees below $n$. The resulting old $A$-linear injection gives
$$
           n\sum_j\ell(p_j')\le(n+d)\sum_{i\in I_0}\ell(zp_i),
$$
where $p'_j$ are the idempotents provided by the observation. Let $n$ tend to infinity and then the rank tolerances to zero. This proves the upper bound for $m_H^t$. For $\kappa_H^t$ choose the ranks strictly positive. For any fixed finite $I_0$ there are at most countably many corresponding indices, since their positive ranks have bounded finite subsums. Count the finite subsets of the active indices. The lower bounds in (6) follow from $zF$ itself.

By classification on old labels, equality of both profiles gives an old isomorphism of the corresponding $V$, hence an isomorphism after tensoring and passing to injective envelopes. The converse follows from (6). Finally $W_U$ has an essential sum of $\mathfrak c$ free copies by [the shear envelope](INJECTIVE.md#3-the-envelope-and-its-uniqueness). Its two old profiles therefore give precisely $W$.

## 7. A continuum of distinct operators even with one generator locally

Take a projection $p$ of constant local rank $\alpha$, for $0<\alpha\le1$, and use $V=Ap$. Such projections exist by [rank selection](COMPLEMENTS.md#5-passing-to-the-whole-chamber). All the resulting operators on the original $W$ satisfy 1, have every matrix difference with the old algebra bijective and have strictly positive growth at every nonzero vector. Nevertheless
$$
                          m_H^t(1)=\alpha
$$
separates their conjugacy classes. Thus a single real interval of multiplicities already survives all the finite observations. The full classification allows measurable variation across the chamber and uncountable multiplicities on its parts.
