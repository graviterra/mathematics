# Rationalizing many singleton simplices together

[Descent](README.md) · [Color constructions](orientation.md) · [Full centers](global.md) · [Endpoint tests](singleton.md)

**Theorem.** Work with an admissible algebraic lift by two coordinates. Suppose all mixed-site comparisons are [localized](replacement.md#the-projected-geometry), and every designated simplex has a four-label center, one singleton corner of weight one, and all other corners full. If each simplex uses at most **two distinct full corners**, a rational hollow lift exists with the same projected sites and populations. There is no restriction on how often a corner is shared. More generally the same conclusion holds with any number of full corners if at most three distinct directions need the compatibility test below.

We also give an extension allowing arbitrary comparison geometry inside additional rational restrictions.

## The common spaces of readings

Let $K=\overline{\mathbb Q}$. At a full site $v$ with height vectors $Y_a\in K^2$ define
$$
W_v=\{u\in(K^2)^*: u(Y_a-Y_b)\in\mathbb Q\ \text{for all labels at }v\}.
$$
This rational vector space has dimension one or two. Indeed the site spans the height plane and admissibility forces some nonconstant rational row there. Evaluating on two independent differences shows that rational independence in $W_v$ implies independence over $K$.

Every full site is a trapezoid in the sense of having two parallel pairs covering its labels, as in [the full-slot argument](global.md#even-corrections-also-exclude-singletons-in-the-relative-interior). If $u$ gives values $0,0,1,1$ up to translation, then $W_v$ has dimension two exactly when the ratio of the lengths of the two parallel pairs, with signs in a common direction, is rational. To check this choose one point as origin, take its pair difference and the difference to a point on the other level as basis, and express the fourth point in that basis. In the rank-one case every such normalized form is the same up to sign.

In each simplex the full support including its center is active. Its two-coordinate height contribution has rank two, so its deficiency is zero or one. We treat them differently.

* In deficiency zero the two height rows can be made rational by an invertible change of frame and addition of affine functions of the projection. The two rows of this frame belong to every $W_v$ on the simplex. They span each of them over $\mathbb Q$, so there is a **single common space** there.
* In deficiency one the [endpoint argument](translated.md#what-deficiency-one-can-still-allow) gives a height covector $\ell$ whose values up to separate translations are $0,1,1,2$ at one exceptional full corner of weight one and $0,0,1,1$ at every other full corner. Call those other full corners regular. Normalize the reading to be $0,1$ at the center. The two endpoint levels have two center labels each. The [endpoint gap identities](global.md#two-endpoint-facts) show that on each level the regular pair differences agree across all regular corners, up to sign, as vectors in $\ker \ell$. This uses equality in the one-dimensional bound because exactly two slots, the exceptional corner and the singleton, have singleton extrema. The exceptional corner is a parallelogram, so its $W_v$ has rank two.

In particular, in each deficiency-one simplex the regular corners have either all rank one or all rank two by the ratio criterion. The list can be empty.


## The only directions that need constraints

Take a deficiency-one simplex with rank-two regular corners. At each such corner choose $u_v\in W_v$ evaluating to one on the common lower pair difference $w$ with a fixed sign. This is possible by rescaling a reading independent of $\ell$, since its evaluation on $w$ is nonzero rational. Then
$$
W_v=\mathbb Q\ell+\mathbb Q u_v,\qquad u_v-u_{v'}\in K\ell.
$$
Count the direction $K\ell$ only when two such spaces $W_v$ differ on the regular corners. For each counted direction take the sum $H_\ell$ of the rational spans of the corresponding $\ell$ and the displayed differences, over all simplices with this direction. If the spaces agree the differences are already rational multiples of the local $\ell$, by evaluation at $w$.

Let $E$ be the rational sum of all $W_v$. Seek a rational linear map
$$
\Phi:E\longrightarrow(\mathbb Q^2)^*
$$
keeping each chosen basis of $W_v$ independent and taking each $H_\ell$ into a line. With at most three counted directions, change basis in the original dual plane to make those directions rational. This is possible by sending three distinct projective points to $0,1,\infty$. In this basis the line constraints are rational linear equations and all required nonvanishings are minors, jointly feasible over $K$ via the original inclusion of $E$. Parametrizing the linear solutions rationally and avoiding the zero set of the product of the minors gives the map. This works also if there are more directions already rationalizable together. With four directions the [four-subspace test](four.md) gives further sufficient conditions.

## Reconstructing the sites

At a full corner with rank two choose two rationally independent forms $u_1,u_2$ of $W_v$ and use a reference label $b$. Set its height to zero and solve
$$
\Phi(u_i)Y'_a=u_i(Y_a-Y_b),\qquad i=1,2.
$$
This gives rational heights and holds for every $u\in W_v$ by linearity. The shape is preserved up to an invertible affine change, so the site is hollow.

At a full corner with rank one, every incident simplex is of deficiency one and this corner is regular. All normalized forms it uses coincide up to sign. For each such form up to sign occurring at rank-one sites, choose the **same** rational unit square in a frame with that transformed form as its first reading. Thus its two levels have equal gaps and the gaps agree between all rank-one regular sites in each simplex of this kind. Singletons receive height zero. Sites not in any mixed test may be realized independently.

In deficiency zero the first reconstruction uses the same linear transformation on all corners in the simplex, since the spaces $W_v$ coincide. More explicitly choose the two forms of the rationalizing frame on this restriction. Evaluate the original heights in that frame and add the projected correction giving rational rows. Subtract the affine interpolation of the reference label values at all corners including the singleton. Finally invert the matrix with rows the images of the two forms under $\Phi$. This is a rational operation on those rational values and agrees with all the prescribed corner heights. Use its values at the center. This preserves every local comparison test.


For a deficiency-one simplex with rank-two regular sites, the oriented lower difference at $v$ is now the unique vector $w'_v$ satisfying
$$
\Phi(\ell)w'_v=0,\qquad \Phi(u_v)w'_v=1.
$$
The equations are the same at every regular site modulo the first equation, by the line constraints. Hence these vectors agree. The upper gaps also agree because the upper difference was a fixed rational multiple of the lower one up to sign, preserved at each site by reconstruction. No alignment of gaps with the exceptional corner is needed.

Use $\Phi(\ell)$ as first reading, subtracting the affine interpolation of its corner minima. The weighted corner endpoints are zero and one after division by $m$. Give the center two labels on either level. Any mixed comparison gives an integer in $[0,1]$ and therefore forces exactly the corresponding corner extrema. Use a complementary rational reading for the second coordinate. In each of the two tests separately rescale this reading so that the common regular gap is one, using any nonzero scale when there are no regular corners. The range of conditional corner means in this reading is $[B/m,(B+m-2)/m]$ for a rational $B$, the weighted sum of the minima. Put the two center values at $(B-1)/m$ and $(B-1)/m+1$. After subtracting the first value the conditional corner mean is strictly between zero and one and the signed mean is integral, since the signed totals are $k b_v$ on corners and $1-km$ at the center, and the within-group differences are integral in this reading. Undo the rescaling when prescribing the actual heights at each level. These are separate center labels, so the prescriptions agree. This completes the proof. In the theorem with two distinct full corners there is at most one regular corner in any deficiency-one simplex. Hence **no direction is counted**. $\square$

## A version with additional arbitrary comparison sets

The same proof can include a collection of further sets of sites, subject to the following hypotheses.

* Every projected comparison over multiple sites is either one of the prescribed simplex comparisons, or lies entirely within one of the further sets.
* On each further set the original lifted restriction has deficiency zero. Its shared sites (those belonging also to any other set or simplex) are affinely independent in projection and are full sites or singletons. The marked simplex centers remain private.

There is no constraint on the means, number of sites in a comparison or relations among the private sites within these sets. For every shared full site include $W_v$ in the construction. In a further set with even one shared full site the whole restriction has two independent rational height rows modulo projection. These give a common basis of all its shared $W_v$. Use the same deficiency-zero construction, interpolating only the shared reference values and extending that affine correction to the rest of the projected span. All private heights are then rational and agree on the shared sites.

If the shared sites are singletons only, choose a rational basis of the evaluation rows extending the projected rows, pad with zero rows to use at most two heights, and subtract affine corrections giving zero at the shared sites. The same argument works without any shared sites. These operations retain the original rational rows on all subsets. This extension proves a simultaneous lift even for some nonlocalized systems.
