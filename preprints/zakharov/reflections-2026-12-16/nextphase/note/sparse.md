# A collinearity obstruction at full normal rank

**Proposed theorem.** Assume the 123-vertex setting, the simultaneous lift and the written incidence and interpolation inputs of [the tensor argument](tensor-next.md). If the exposing forms span dimension six, **some three distinct projective tags must be collinear**. The conclusion holds for any choice of private relative-interior marker on each carrier. No deletion hypothesis on tag groups is required. The argument below is written mathematics.

Use the notation of the [codimension-one argument](tensor-next.md#removing-the-group-deletion-hypothesis-in-codimension-one). The support of a vector $v$ consists of the tag groups with at least one normal nonzero at $v$. Assume there is no collinear triple of distinct tags. By [the general count](eleven.md) there are $M\ge13$ normals, with at most two per tag. Every tag tensor has rank at least four in the sense that its contraction kernel $K_i$ has dimension at most two. Indeed a low tag would force at least $d-3\ge4$ collinear other tags by the low-tag proposition. Use $W$ for the span of **all** vectors supported on at most two groups, $E=W^\perp$ and $k=\dim E$. The preceding tensor argument, including the [hexagon estimate](hex.md), gives $k\ge2$. We derive a contradiction.

## The part invisible to sparse vectors

Let $U_i$ be the vector subspace supported on group $i$ alone, of dimension $r_i$. These subspaces form a direct sum since the normals span. Write $r=\sum r_i$. Each $r_i$ is at most the group size, hence at most two. The sum of any four independent such directions would involve at most four groups, together containing at most eight normals. At least five of the other normals would then annihilate a four-space, contradicting independence of every three normals. Thus $r\le3$.

For each $\eta\in E$ the contracted family satisfies
$$
 \eta T(s)\in\bigoplus_i\operatorname{Sym}^3 U_i .
$$
Indeed contracting $T(s)$ by three normals involving at least two distinct groups gives a vector supported on at most those two groups, or zero. A third group in the three contractions gives zero by the mixed contraction identity. If precisely two groups occur, contraction by any third group gives zero by that same identity. Thus every mixed cubic entry of $\eta T(s)$ vanishes. To justify the displayed decomposition even with nonremovable groups, embed $V$ via all the normal coordinates. In the direct sum of the coordinate groups only pure cubic terms remain. Contracting twice with coordinates of group $i$ isolates its pure part and gives vectors in $V$ with only that group active, hence in $U_i$. By symmetry this pure cubic belongs to $\operatorname{Sym}^3 U_i$.

In particular $r>0$, since otherwise $E$ would kill the entire lift and its common annihilator has dimension at most one. For a group $i$ with $r_i>0$, evaluate at its tag $s_i$. The pure $i$ component is zero because all normals in this group kill the tensor. The span of the group normals has rank at least $r_i$ upon restriction to $W$. Thus
$$
 k\le 2-r_i+\sum_{j\ne i}\dim\operatorname{Sym}^3 U_j.
$$
In fact the kernel in $E$ of contraction at $s_i$ and any $r_i$ group normals independent modulo $E$ belong to $K_i$, of dimension at most two. If some $r_i=2$, the other dimensions sum to at most one, impossible for $k\ge2$. Hence all nonzero $U_i$ are lines and $k\le r\le3$.

## Codimension three

Here $r=3$, so $W$ is exhausted by three single-group lines. All but at most six normals lie in $E$, a three-space. If $h\ge M-6$ normals lie there they form, after normalization, a convex $h$-gon. By the [polygon incidence count](hex.md#a-hexagon-of-normals), their total incidences are at most $123+9h$. Indeed if $t$ vertices belong to every one of these carriers, each other vertex belongs to at most two and those two must be adjacent. The resulting bound is $ht+(123-t)+h(9-t)$. Hence total incidences $D$ satisfy
$$
 D\le123+9h+32(M-h)\le261+9M .
$$
But the uncapped sum of the [general slot inequalities](eleven.md#slot-inequality-and-summation) gives $648\cdot123\le1346(32-M)+137D$, which requires $137D\ge36632+1346M$. This is impossible.

## Codimension two

Complete the $r$ single-group axes to a basis of $W$ from vectors supported on at most two groups. Call a group active if some normal restricts nontrivially to $W$. At most $r+2(4-r)=8-r$ groups are active. At most two normals in the entire system belong to $E$, by three-normal independence. Thus $M\ge13$ requires six active groups, $r=2$, and $M=13$ or $14$. Equality in the count of active groups means the two axes, say $u_p,u_q$, and the two remaining basis vectors have disjoint group supports of sizes $1,1,2,2$.

No normal kills the entire lift. To see this, for $\eta\in E$ the value $\eta T(s_p)$ is a multiple of $u_q^3$ and the map is nonzero. Otherwise $K_p$ would contain $E$ and a group normal outside $E$. Similarly evaluation at $s_q$ gives a nonzero map into the multiples of $u_p^3$. Suppose a normal $f$ killed the lift. It would belong to every $K_i$. There is a doubled active group disjoint from $f$ since at least eleven normals outside $E$ occur in six groups. Its two normals and $f$ would be three independent members of the same $K_i$, impossible.

Take any carrier with two private sites and normal $f$ at tag $i$. Its map $fT$ has rank one since it kills two independent classes and is nonzero. Write it as $\lambda(s)C$ with $C$ a nonzero cubic. If a normal of tag $j$ contracts $C$ nontrivially then $\lambda(s_j)=0$ by symmetry. Since also $\lambda(s_i)=0$ and no three distinct tags are collinear, $C$ is supported on at most two groups, including $i$ among the allowed groups. In particular $C\in\operatorname{Sym}^3 W$, as is seen by contracting twice. Thus $\eta fT=0$ for every $\eta\in E$. The evaluations in the last paragraph force $f(u_p)=f(u_q)=0$.

If the cubic is supported solely on its own group $i$, then $U_i$ is nonzero. Thus $i=p$ or $q$. For such $i$ the vanishing of $f$ on both axes forces $f\in E$, because the remaining basis vectors miss $i$. We allow this as an exception.

Indeed, for every two-private normal except a normal in $E$ at $p$ or $q$, the preceding paragraph gives a foreign group $j$ with some normal acting nontrivially on $C$. This group is active, and $K_j$ contains $f$ as well as the normals of $j$. It must therefore be a singleton group. At most one such group is possible because at least eleven normals outside $E$ occupy six active groups. At most one foreign normal can kill its tensor, by independence of every three normals. When one normal in $E$ belongs to an active group, all active groups are doubled, and the exception just described is the only possible two-private normal. There cannot be two exceptions since there is at least one normal outside the active groups.

If every face has one private site, the [fifteen-carrier count](thirteen.md) contradicts $M\le14$. Otherwise there is exactly one two-private face, and $M=13$ with exactly two normals in $E$. Indeed twelve normals outside $E$ force all active groups doubled with no active normal in $E$. Among the two basis vectors supported on two groups each, at least one has four normals outside $E$ on its two groups, since just one of six groups has only one such normal. These four vanish on the other three basis vectors. Together with the two normals in $E$ they thus lie in a three-space. This is a convex hexagon after normalization, giving $D\le401$. The [hexagon parity argument](hex.md) now applies directly. It needs at most two double carriers, no exact pair site between two double carriers, and the stated total incidence cap. This gives the final contradiction.

This rules out full normal rank with no collinear triple. The [rank-five analysis](sharpener.md) treats the lower rank separately.
