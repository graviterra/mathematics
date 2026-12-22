# Which rank limits can be reconstructed from their finite observations?

**Graviterra · Gaussian flags and reconstruction · Written theorem**

Let $D_0$ consist of all old completed Gaussian predicates and all finite constructions with an invisible division ring $K$ of named operators. Use the hypotheses of [the scalar action theorem](SCALAR-MODULES.md), in particular right amenability over the prescribed central $B$ and cardinality at most continuum. The example of a single shear is $K=B(t)$ with $t=U$. Let $D_1$ be the abstract rank completion. On the original $W$ fix an interpretation of $D_0$ given by an extension with complete ranked labels. The problem is to recover the **actual subspace** of $W^n$ representing each member of $D_1$ from this fixed concrete $D_0$.

For $J\in D_1$ and $x\in W^n$ in the same arity set
$$
 \operatorname{cl}_0 J=\bigwedge_{\substack{P\in D_0\\J\subseteq P}}P,\qquad
 \tau(x)=\bigwedge_{\substack{P\in D_0\\x\in P(W)}}P .
$$
The infima are in $D_1$. This closure is computed by all finite observations above a label. It is extensive, monotone and idempotent. Denote its fixed labels by $D_\cap$. They are exactly the arbitrary intersections of finite constructions, equivalently the decreasing limits of sequences of finite constructions. Write $h_J$ for the local rank of $J$ on the chamber.

## 1. The exact range for a tuple

Allow all interpretations of $D_1$ on $W$ that give the specified $D_0$ on these same vectors, with the given ranks and operations. Such interpretations have literal meets and complete vector spaces by [automatic completeness](NONAMBIENT.md#4-the-new-supports-and-cosets-are-automatic). If $[K:B]=\infty$, the possible least supports $\sigma_1(x)$ of a prescribed finite tuple $x$ are **exactly**
$$
                  \boxed{\quad J\in D_1,\quad
                              \operatorname{cl}_0 J=\tau(x).\quad}        \tag{1}
$$
Even one suitably chosen full interpretation and all its conjugates by automorphisms fixing $D_0$ suffice. In particular the possible local ranks, up to null sets, are exactly the measurable functions $f$ such that
$$
            0\le f\le h_{\tau(x)},\qquad
                  \{f>0\}=\{h_{\tau(x)}>0\}\quad\text{a.e.}        \tag{2}
$$
For a nonzero tuple the possible numerical ranks form the half-open interval $(0,r(\tau(x))]$. For a single shear its right endpoint is the [asymptotic old orbit growth](FINITE-RESOLVENT.md#4-the-least-possible-rank-of-a-finite-test). In finite degree every label is already fixed by this closure, as proved in Section 4.

**Proof of (1).** For any full interpretation $x\in P(W)$ precisely when $\sigma_1(x)\subseteq P$. This proves necessity. Use a [rich representation of $D_1$](LIFTING.md#1-a-universal-representation-of-a-complete-ranked-diagram) in which every label is the support of a tuple. Its restriction to the old labels is the original model, and its named operators can be identified with the prescribed ones by [simultaneous conjugacy](NONAMBIENT.md#7-finite-field-degree-and-the-isomorphism). For the original shear one can simply use the full arithmetic interpretation, reading out a tuple of functions enumerating a representative of $J$ at each sufficiently large stage.

Choose a tuple $y$ with support $J$ in that representation. By the equality of the two meets, $y$ satisfies exactly the same $D_0$ conditions as $x$. The correspondence of their entries, extended over rational spans, is a partial match by rational preimages. The [partial matching theorem](NONAMBIENT.md#7-finite-field-degree-and-the-isomorphism) extends it to an automorphism $g$ preserving all $D_0$ predicates with $gx=y$. Transport the full interpretation by $g^{-1}$. This gives the claimed support of $x$ while retaining every named operator, since $g$ fixes its graph.

## 2. Arbitrarily small supports with prescribed finite hull

Write $L=\tau(x)$. A label $J$ with $\operatorname{cl}_0J=L$ lies in $L$ and must have the same central carrier, since every old central event gives a finite test. This proves necessity in (2).

For any $\epsilon>0$ there is a label $J'\subseteq L$ with $\operatorname{cl}_0J'=L$ and local rank at most $\epsilon$ everywhere up to null sets. Take $n$ of the independent vectors with arbitrarily small enlarged support from [the comparison theorem](COMPLETION-MAP.md#3-the-comparison-with-a-given-interpretation), each with local profile at most $\epsilon/n$ for $n>0$. Their joint support $Y$ has profile at most $\epsilon$ and finite hull the whole $n$th power. This last statement is precisely the row-kernel test and independence over $S=A\otimes_B K$.

Project $Y$ onto $L$ along an old complement $O$, obtaining $J'$. This decreases the local rank. If $P\in D_0$ contains $J'$, then $Y$ is contained in the inverse image of $P$ by that projection. This inverse image is
$$
                             (P\cap L)+O.
$$
It belongs to $D_\cap$, since one can replace $L$ by a decreasing sequence of finite approximations and pass to the limit by rank continuity. The inverse image must therefore be full. This implies $L\subseteq P$ and proves the claim.

To prescribe $f$ as in (2), partition its positive set into countably many old central events where $f$ has a positive lower bound. Use the preceding construction with $\epsilon$ below that bound on each event. Enlarge the selected sublabel inside $L$ there to profile $f$, by [profile comparison and old rank selection](NONAMBIENT.md#3-exact-transversality-by-old-maps). In detail split off the selected sublabel in $L$, transfer the complement to an old label of the same profile, and choose the missing profile there. Paste these labels and use zero elsewhere. If a finite test contains the pasted label then its restriction on each event contains $L$ there, since the restricted finite test with the full space off that event is again finite. Thus the paste has the required finite hull. For any numerical rank in the claimed interval use a constant positive fraction of $h_L$.

## 3. Universally fixed labels and all possible memberships

Write $L=\tau(x)$. For any $Q\in D_1$,
$$
\begin{aligned}
 x\in Q(W)\text{ in every interpretation}
       &\iff L\subseteq Q,\\
 x\in Q(W)\text{ in at least one interpretation}
       &\iff \operatorname{cl}_0(Q\cap L)=L .
\end{aligned}                                                       \tag{3}
$$
The first equivalence uses the largest possible support $L$ from (1). For the second, any admissible support inside $Q$ lies in $Q\cap L$, and conversely that intersection itself works when it has hull $L$.

It follows that
$$
 \boxed{\quad Q(W)\text{ is the same subspace in every interpretation}
                       \quad\Longleftrightarrow\quad Q\in D_\cap .\quad}
$$
An intersection is fixed by literal meets. Conversely in the rich interpretation take $x$ of support $Q$. If $Q\subsetneq\operatorname{cl}_0Q$, the first criterion of (3) gives another interpretation excluding $x$. In particular for the shear the automorphisms preserving all the completed old observations and commuting with $U$ fix exactly those new labels in $D_\cap$, when we test subspaces in the original arithmetic interpretation of $D_1$.

## 4. Finite degree

When $d=[K:B]$ is finite, in fact $D_1=D_0$. Take a basis $w_1=1,\ldots,w_d$ and the transfer to old labels $\widehat P$ of [the finite degree proof](NONAMBIENT.md#7-finite-field-degree-and-the-isomorphism). The map scales rank distance by $d$. For each finite label $P$,
$$
           P=H^{-1}(\widehat P),\qquad H(v)=(w_1v,\ldots,w_d v).
$$
The inclusion from left to right follows by transferring witnesses. Conversely, each row over $S$ vanishing on $P$ has its transferred matrix vanishing on $\widehat P$. This follows by transferring the inclusion in the row kernel, since transfer preserves intersections and also kernels by the equations defining the transfer. If $H(v)\in\widehat P$, apply that matrix and use $w_1=1$ to see that the original row kills $v$. The [row-kernel identity](NONAMBIENT.md#5-all-finite-predicates-are-intersections-of-row-kernels) gives $v\in P$.

Along a rank Cauchy sequence of $P$, the transferred labels converge to an **old** predicate. Taking the inverse image by $H$ is rank continuous by intersecting with the fixed graph and projecting. That inverse image is already a finite construction over the old predicate, proving the claim. Thus (1) reduces to the single value $J=\tau(x)$, and (3) still holds. The interval assertion in (2) applies to infinite degree only.

For graphs, the fixed predicates of Section 3 admit an [intrinsic algebraic description](QUOTIENT.md).
