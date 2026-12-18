# Why a single chain controls every matrix size

Let $V$ be a rational vector space of finite dimension $n$ and $A=(A_i)$ a finite list of subspaces, called markings. Put

$$
E=\{g\in\operatorname{End}_{\mathbb Q}(V):gA_i\subseteq A_i\ \text{for every }i\}.
$$

A subspace of $V$ is stable if it is preserved by all of $E$. In $V^r$ use the diagonal action of the same map on every entry. This condition survives sums, intersections, rational matrix images and inverse images. Fix a subspace $B$ of dimension $b$.

## The single-cut equivalence

Choose a maximal chain of stable subspaces $0=U_0<\cdots<U_l=V$. The [finite independence theorem](lean/TetraStereo/Combinatorics/RationalSplit.lean#L615) proves the existence of a chain of length at most $n$ with the following equivalence, simultaneously for every $B$.

1. The restricted family of matrix tests described below passes.
2. Every stable tuple space $S\le V^r$ in every finite arity satisfies

$$
n\dim(S\cap B^r)=b\dim S.
$$

3. There is a projection $P\in E$ onto $B$, and $n\dim(U_i\cap B)=b\dim U_i$ at each chain entry.

For the restricted tests take any rational matrix $M$ from $t$ copies to $r$ copies and a box $D$ whose factors are markings or zero. Check the displayed identity on the full input space, $D$, $M^{-1}D$, and $M(V^t)+D$. Thus the first condition follows immediately from the second. These tests also belong to the ordinary finite matrix language. A product of markings is the intersection of their inverse images by coordinate projections.

## Why the projection is forced

Rank-nullity on the two input spaces $V^t$ and $B^t$ shows that the inclusion

$$
M(B^t)+(D\cap B^r)\ \subseteq\ (M(V^t)+D)\cap B^r
$$

is an equality. The case $V=0$ is immediate. Thus any system of linear congruences modulo the markings with targets in $B$ that can be solved in $V$ can be solved in $B$. Take unknowns for the images of a basis of $V$. Ask to fix a basis of $B$ and to send each basis of each marking into that marking. The identity solves these equations in $V$, so there is a solution in $B$. This is the required [retraction and common complement](lean/TetraStereo/Combinatorics/RationalSplit.lean#L194).

For a stable $U$ with basis $u_1,\ldots,u_k$, the image of $E^k$ under the map $(g_i)\mapsto\sum_i g_i u_i$ is exactly $U$. Stability gives one inclusion and scalar multiples of the identity give the other. Encode the endomorphisms by their values on a basis. Preserving the markings is a list of matrix membership conditions. Append a zero row condition to express the kernel of evaluation. The two rank tests and rank-nullity give the required proportion for the image. The projection just constructed ensures that the image with entries restricted to $B$ is precisely $U\cap B$. This proves balance on every stable subspace.

## Why the chain suffices

For stable $U,W$ one has

$$
(U+W)\cap B=(U\cap B)+(W\cap B).
$$

Apply $P$ to any decomposition of a vector on the left. Thus both dimension functions, before and after intersection with $B$, obey the modular identity on stable spaces.

For any stable $S$ follow $S\cap U_i$ up the chain. If it grows at step $i$, the sum of $S\cap U_i$ and $U_{i-1}$ must be $U_i$ by maximality. The modular identity then gives the same dimension increments as the full chain, both before and after intersecting with $B$. If there is no growth, both increments are zero. This proves the proportion on $S$.

For a stable tuple space, successively impose zero in one coordinate and project onto the next. Each resulting image in $V$ is stable. Applying $P$ coordinatewise to a preimage shows that restricting to $B$ commutes with taking this image. Rank-nullity sums the one-coordinate identities. This proves the second condition for every arity.

**A necessary size bound.** Subtract the balance identities on two nested stable spaces of dimensions differing by $m>0$. If $b>0$, the integer increment in their intersections with $B$ equals $bm/n$, so $bm\ge n$. In a sequence whose smallest positive bin mass tends to zero, every positive stable dimension increment must grow without bound. [Lean proof](lean/TetraStereo/Combinatorics/RationalSplit.lean#L1089)

## How both blocks enter

Now let $V$ be the direct sum of finitely many outside bins $B_j$ with projections $P_j$. Testing against each bin separately forces these very projections to preserve the markings. Indeed, the spaces $A_i\cap B_j$ are independent and their dimensions sum to $\dim A_i$ by the individual proportions. The [bin criterion](lean/TetraStereo/Combinatorics/RationalSplit.lean#L1066) gives the two-sided test with the same stable chain for all bins.

For a mask, meaning a sum of selected bins, the corresponding projection is the sum of the selected projections. Each stable subspace splits across the bins, so the chain counts add. The single-cut result therefore applies to every mask.

Let $S$ be any matrix expression on the markings and $T$ any matrix expression on outside masks. Form the array space $S\boxtimes T$ whose columns lie in $S$ and rows in $T$. Eliminate the outside coordinates one at a time. Each pivot of $T$ is a mask since all linear maps acting within a bin preserve its inputs. A nonzero pivot in one bin has a scalar witness valid throughout that bin. Applying that witness to each entry of a vector in $S$ lifts the vector on that bin into the array. Thus the pivot of the array is exactly the restriction of $S$ to the corresponding mask. Summing the pivot dimensions gives

$$
n\dim(S\boxtimes T)=\dim S\dim T.
$$

The [finite box theorem](lean/TetraStereo/Combinatorics/RationalSplit.lean#L982) proves this sufficient direction with no restriction on either matrix size. Necessity of the per-bin tests for a given outside language presupposes that it can isolate the individual bins, as happens with both signs of a graded coordinate. A coarser list of masks need not have that property.

The chain can depend on the finite stage. Neither the theorem nor the size bound gives a dimension-independent reduction in a rank limit.
