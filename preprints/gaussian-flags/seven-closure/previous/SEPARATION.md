# A rank gap between the two ways to perform one binary shear

The [earlier theorem](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/TRANSPORT.md) gave a tail diameter of at least $1/24$ for at least one of four sequences of canonical maps. There is a more direct obstruction. It compares two maps **at a single pair of resolutions**. The key is the eight-element symmetry group of an ordered binary flag.

## Claim

Work over the rationals with the signed three-bit chain law (O2), exact disjoint independence (A2) in all frames including their smaller supports, and rank-preserving equivariance of the generated system under binary basis changes. Equivariance here is the linear-label part of (O1). A version averaged over changes of frame drops this last assumption.

Use $p,q,r$ and the notation of the earlier proof. Consider the shear $p\mapsto p+r$, fixing $q,r$. Let $U_I$ be the canonical positive change of splitting from $p$ to $p+r$ using a finite grid $I$ and common opposite-side flag $p^*$. Let $V_J$ implement the same shear on dual labels, from $r^*$ to $r^*+p^*$ using a finite grid $J$ and the opposite-side flag $r$. Here a starred label denotes a negative singleton, and $p+r$ inside a label denotes binary addition. Write $d$ for normalized rank of a difference of maps.

* At any grids with a median cut in either one, $d(U_I,V_J)\ge1/16$.
* As either grid refines with dense union, the lower limit is **at least $1/8$**, uniformly in the other grid.
* For every fixed finite grid $I$ and any refining sequence $I_k$ with dense union, $\liminf_k d(U_I,U_{I_k})\ge1/8$. The same conclusion holds for the negative sequence and for every elementary shear. In particular **no subsequence of these refinements is rank Cauchy**.

The two maps both approach the right images on all fixed cuts of the two changing labels, by the reconstruction in the earlier proof. They need not agree on vectors. In particular, a construction that tries to synchronize the two maps themselves in rank cannot work.

## 1. Realizing the symmetry without changing ranks

We may use actual linear automorphisms for the calculation. If the action is initially specified only on subspaces, take one copy of the model per element $g$ of the group generated below, use the label $g^{-1}p$ in summand $g$ for a label $p$, and similarly for every other label. On the sum take the original distinguished spaces of the enlarged arity with rank divided by the group order. Permuting summands by left multiplication implements the group. The only non-block-diagonal maps needed are scalar matrices permuting summands and compositions with maps having distinguished graphs.

The canonical transports are block diagonal under this construction. Each transport graph is given by sums, intersections and rational matrix operations on the finite cuts. Indeed it is the sum over bins of graphs relating the two representatives of a lower-flag quotient by requiring their difference to be in the previous lower cut. A change of labels preserving ranks of constructions therefore preserves all the distances under consideration. With no such equivariance, the same proof gives the assertions for **the arithmetic mean of the distances** over the eight relabelled models. For that application we use the splitting identities inside each copy. We do not assert that an arbitrary direct mixture preserves independence between constructions.

## 2. The commutator

Let $X$ send $p$ to $p+q$ and fix $q,r$. Let $Y$ send $q$ to $q+r$ and fix $p,r$. The involution
$$
 Z=XYXY
$$
is our shear. It commutes with both $X,Y$. In a splitting by the three original scores $a,b,c$, the lower cuts in $a$ are supplied by $p^*$ and the lower cuts in $-c$ by $r$. Both lower flags are preserved by $Z$. Here and below endpoints have zero rank. The projections onto the two sets of bins commute by exact independence, as in the earlier proof.

Let $A_I$ be the block diagonal of $Z$ in the $a$ bins. Let $B_J$ be its block diagonal in the $-c$ bins. These are involutions since $Z$ preserves the corresponding lower flags and diagonal extraction multiplies on triangular maps. Then
$$
            U_I=Z A_I,\qquad V_J=Z B_J .
$$
Indeed $Z$ maps the old splitting to the new one, and multiplying by the inverse of its diagonal makes the action on each successive quotient the identity. In particular $U_I-I_{\rm op}$ and $V_J-I_{\rm op}$ are nilpotent, where $I_{\rm op}$ denotes the identity map.

The change $Y$ fixes $p,p^*$ and hence commutes with every $U_I$. Likewise $X$ fixes $r,r^*$ and commutes with every $V_J$. Conjugation by $Z$ takes **each map to its inverse**. These three identities are the missing link between the positive and the dual procedures.

Set $U=U_I,V=V_J$. Conjugation is a rank isometry, so
$$
 d(U,XUX^{-1})\le 2d(U,V).
$$
Conjugating $U$ by $XY$ has the same effect as conjugating it by $X$. Two such conjugations give $U^{-1}$. Consequently
$$
 \operatorname{rk}(U-I_{\rm op})=d(U,U^{-1})\le4d(U,V). \tag{1}
$$
For the equality, $U+I_{\rm op}$ is invertible by nilpotence and rational division by two. This proves the same estimate for $V$ by interchanging the roles, since $(YX)^2=Z$ too. [Lean](lean/TetraStereo/Combinatorics/SevenTransport.lean) checks the metric argument from these conjugation identities.

At a median cut, the image of the old upper half is the new upper half. The intersection has rank $1/4$ by independence on a basis containing the two labels. Thus the movement is at least $1/4$, proving the first bound. For the limiting bound put $L=p\boxplus r$, $-L=H_-\boxplus q$. The positive transport preserves both full flags and $q$ because their cuts split in both bin decompositions. The image of the median of $(2p)\boxplus(-L)$ approaches the median of $(2(p+r))\boxplus(-L)$. This follows by rounding the input scores on a fixed finite grid, then refining the transport grid. The target has no atom at zero. The two medians are complementary by the splitting in the frame $p,p+r,q$, because the two differences from the common plane total are opposite. Therefore $\liminf\operatorname{rk}(U-I_{\rm op})\ge1/2$. The dual calculation is the same with the signs exchanged. Now (1) proves the second claim.

## 3. One sequence compared with itself

Write $\pi_I,\rho_J$ for diagonal extraction in the two grids. For any fixed $J$,
$$
 d(A_{I_k},\rho_J A_{I_k})\longrightarrow0 .
$$
To see this, $A_{I_k}$ preserves the two sides of the total $L$ and both sides of every bin of $a$ on its grid. In the original splitting $-c=a-L$. The bins of $-c$ are approximable in rank by rectangular sets of $a,L$ on a fixed coarse grid by clipping tails and discarding shrinking boundary strips. These rectangular sets use only the original inputs and their opposites. They are preserved exactly for all sufficiently large $k$ when the coarse $a$ grid is drawn from the refining sequence. The rank of the off-diagonal column at a bin is the rank lost by its image modulo that bin. There are only finitely many bins of $J$, so the sum of those losses tends to zero. The same argument gives $d(B_{J_m},\pi_I B_{J_m})\to0$ for any fixed $I$.

Diagonal extraction in a fixed lower flag cannot increase rank on triangular differences. This follows by adding the ranks of the induced maps on successive quotients of the image. In our case the two diagonal operations commute and preserve triangularity for the other lower flag. Fix $I,J$. Then
$$
\begin{aligned}
 d(U_I,U_{I_k}) &= d(A_I,A_{I_k})\\
 &\ge d(\rho_J A_I,\rho_J A_{I_k})\\
 &\ge d(B_J,A_{I_k})-d(B_J,\pi_I B_J)
                     -d(A_{I_k},\rho_J A_{I_k}).
\end{aligned}
$$
The first term in the last line is $d(V_J,U_{I_k})$, whose lower limit is at least $1/8$. First send $k$ to infinity with $J$ fixed. Then let $J$ refine. This proves the third claim without interchanging two limits. The argument with the two coordinate roles exchanged proves the dual case.

The separation already holds if both grids are independently chosen at each stage of refinement. The single-sequence bound concerns comparison with a **fixed** earlier grid. It makes no claim of a uniform lower bound for every pair of consecutive grids.
