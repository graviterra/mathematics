# One binary witness for the uniform adjoint defect

**Graviterra · Gaussian flags and quantitative reconstruction · Written proofs**

Use [the joint duality setting](DUALITY.md). Thus $U$ is the shear, $C=M_c$ for $c$ transcendental over $B$, and $g$ is a rational linear automorphism fixing every old label on tuples and carrying the ranked joint diagram $D[U,C]$ onto itself. This note distinguishes arbitrary such $g$ from those satisfying $g^2=1$. All attainments can be chosen to commute with the 168 frame permutations.

Set $T=gUg^{-1}$ and $S=gCg^{-1}$. Record the two errors for exchanging the specified operators and the two defects for transporting their adjoints,
$$
       e_U=\ell(T-C),\qquad e_C=\ell(S-U),\qquad
       d_U=\ell(T^*-T^{-1}),\qquad d_C=\ell(S^*-S).
$$
Let $d$ be the [uniform defect](DUALITY.md#5-exact-tradeoff-when-adjoints-are-only-approximately-preserved) across all finite arities,
$$
              d=\sup_{m\ge1,\ P\in D[U,C]_m}
                  \frac{\rho(g(P^\perp),(gP)^\perp)}{m}.
$$

**Theorem.** This supremum is always attained on a single binary graph of the form $\Gamma_{z U+(1-z) C}$, with $z$ an old central projection depending on $g$. The attainable five numbers are exactly the following, all in $[0,1]$.

* For arbitrary $g$,
$$
       \max(d_U,d_C)\le d\le d_U+d_C,\qquad
                2e_U+d_U\ge1,\qquad 2e_C+d_C\ge1 .                \tag{1}
$$
* For $g^2=1$ replace the last two inequalities by
$$
        e_U=e_C=e,\qquad
                e\ge\frac{1-d}{2}+2d-d_U-d_C .                    \tag{2}
$$

For example, with $d_U=1$ and $d_C=0$, an unrestricted exchange can satisfy $e_U=0$ and $e_C=1/2$. An involution with these same defects has both errors one. The individual-generator tradeoff alone does not impose this restriction.

## 1. Measuring the defect on events

By [the enlarged center theorem](ENLARGED-CENTER.md) the center of the joint graph algebra consists of measurable pastings of constants from $B(U,C)$. Both $T,S$ belong to it, since $U,C$ do and conjugation preserves that center. The adjoint preserves the same center and maps each old central event $z$ to another old central event $z^*$ with the same mass. For a central element $a$ let $[a\ne0]$ be the old event on which its scalar value is nonzero. This is the image projection of $a$, since nonzero field values have inverses on their pieces. In particular its mass is $\ell(a)$. Taking adjoints sends this projection to $[a^*\ne0]$, by applying the adjoint to the inverse on its support.

Define
$$
             E_U=[T^*\ne T^{-1}],\qquad E_C=[S^*\ne S].
$$
Both are fixed by the adjoint. Indeed the adjoint difference for the first comparison is $T-(T^*)^{-1}$, with the same nonzero event as $T^*-T^{-1}$ by multiplication by units. For the second it is the negative of the original difference.

Outside $E_U\cup E_C$ every adjoint comparison agrees. This complementary event is self-adjoint, so one can restrict to it, identify the two images of the annihilators of the generator graphs, and pass through rational operations and rank limits. Old labels agree since their annihilators are old. Thus $d\le\mu(E_U\cup E_C)$. Conversely set $z=E_U$ in the graph appearing in the theorem. Its transported adjoint differs from the adjoint of its transport by the two differences on $E_U$ and its complement respectively, with sign irrelevant. This gives the union event and proves
$$
                          d=\mu(E_U\cup E_C).                      \tag{3}
$$
We used that the graph distance is twice operator rank and that annihilators of graphs just swap variables and negate one coordinate after taking the adjoint. The event bounds in (1) follow. The first error inequality is the [single shear comparison](DUALITY.md#5-exact-tradeoff-when-adjoints-are-only-approximately-preserved). The second follows from $\ell(U-U^*)=1$ and the triangle inequality through $S,S^*$.

## 2. Extra restriction on involutions

Suppose conjugation by $g$ squares to the identity on the joint diagram. This weaker hypothesis than $g^2=1$ already suffices for the lower bound. Since every old event is fixed by conjugation, the events $[T=C]$ and $[S=U]$ coincide. Write $Z$ for this common event. Likewise $[T=C^{-1}]=[S=U^{-1}]$.

On $Z^*$ we have $T^*=C$ and $S^*=U^{-1}$. The vanishing of each defect there is thus exactly the same condition by the second event equality. Since $E_U,E_C$ are self-adjoint they agree on $Z$ also. Consequently no agreement is possible on their symmetric difference, of mass $2d-d_U-d_C$.

On the self-adjoint complement of their union, $Z$ and $Z^*$ are disjoint after restriction. Otherwise one would have both $T=C$ and $T^{-1}=T^*=C$, impossible since $C-C^{-1}$ is a unit. These restricted events have equal mass, so at most half of the complement can contribute agreement. Adding the two losses gives (2).

## 3. Realizing all the bounds

Partition the continuously distributed absolute total score into self-adjoint events of masses
$$
     1-d,\qquad d-d_C,\qquad d-d_U,\qquad d_U+d_C-d ,
$$
carrying respectively neither defect, only the shear defect, only the ordinary scalar defect, and both. Every such event has two halves exchanged by the adjoint, from the signs of the total. It can be subdivided further in arbitrary proportions by absolute total. These splits are also invariant under frame permutations. The entries below prescribe $T,S$ on each half, and each prescription is a field automorphism of $B(U,C)$ over $B$. They paste and lift by [the joint exchange construction](DUALITY.md#3-the-construction-attaining-one-half). Involutive substitutions lift to rational involutions by the same argument.

For arbitrary $g$, choose $T$ from the following table. Each entry gives its values on the positive and negative halves in that order.

| Shear defect on the event | Least error on the event | Error one |
|---|---|---|
| Absent | $(C,C^{-1})$ | $(C+1,(C+1)^{-1})$ |
| Present | $(C,C)$ | $(C+1,C+1)$ |

Choose $S$ independently.

| Ordinary scalar defect on the event | Least error on the event | Error one |
|---|---|---|
| Absent | $(U,U^{-1})$ | $(U+1,U^{-1}+1)$ |
| Present | $(U,U)$ | $(U+1,U+1)$ |

In each least-error column the error fraction is $1/2$ for absent defect and zero for present defect. Each substitution is a swap followed by separate fractional linear transformations, so every combination is allowed. The table follows from $U^*=U^{-1}$, $C^*=C$ and the exchange of halves. Subdivide the four events to interpolate independently between their two columns. For example use the same mixture fraction for the shear column on all events, then refine each piece with the desired ordinary column fraction. This realizes (1).

For involutions use the following table. An entry lists $(T,S)$ on the positive half followed by $(T,S)$ on the negative half.

| Defects | Least common error | Common error one |
|---|---|---|
| Neither | $(C,U)$ and $(C^{-1},U^{-1})$ | $(U,C)$ and $(U,C)$ |
| Shear only | $(1-U,C)$ and $(1-U,C)$ | Same |
| Ordinary only | $(U,C)$ and $(U,1-C)$ | Same |
| Both | $(C,U)$ and $(C,U)$ | $(1-U,C)$ and $(1-U,1-C)$ |

Each half-substitution squares to the identity. The reflection $1-U$ has full shear defect since $(1-U^{-1})(1-U)-1$ is a nonzero rational function. Direct substitution verifies the other entries. In order down the table the least common errors are $1/2,1,1,0$. Their weighted average is exactly (2). Subdividing between the two columns realizes every larger common error up to one.

All comparisons use the joint ranked diagram. No condition that $g$ carry the full arithmetic table onto itself is imposed.
