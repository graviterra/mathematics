# None of the six affine types admits a rational extension

**Theorem.** For each of the eight [layouts](layouts.txt), every vector modulo every odd integer $p\ge3$ is a sum of exactly $p-1$ points of the layout, allowing repetition. In particular no distinct rational point anywhere in five-space can be adjoined while retaining the unit property. This last conclusion is invariant under rational affine equivalence and applies to all six affine types. A larger configuration could still avoid all six.

The proof extends the [cube covering argument](https://github.com/graviterra/mathematics/blob/main/preprints/zakharov/reflections-2026-12-16/plane/SATURATION.md) to **any two distinct rational axial coordinates on each axis** when all axes use the same transverse triangle. All the axial slots can be placed on a single axis.

## The six templates

Use three spatial coordinates and three transverse coordinates whose sum is one. Write $e_i$ for a standard vector in three dimensions and $\mathbf1=(1,1,1)$.

* Over each cube corner $(\pm1,\pm1,\pm1)$ take the triangle $\{e_j:1\le j\le3\}$. All signs are independent.
* On each spatial axis $i$, take two sites $a_i e_i,b_i e_i$ with distinct rational $a_i,b_i$. Over each site take the same transverse triangle. In the shifted case S its points are $e_j+(1,-1/2,-1/2)$. In the doubled case D they are $\mathbf1-2e_j$.

For general axial coordinates we prove coverage modulo every odd $p\ge3$ for which their denominators and all three differences $a_i-b_i$ are units. The rational extension obstruction applies since all sufficiently large primes qualify. The generalized templates need not themselves be unit configurations.

For the indicated frame numbers, transform the original spatial coordinates $(x,y,z)$ by the following table. Here $b_i=-a_i$.

| S | D | New spatial coordinates | $(a_1,a_2,a_3)$ |
|---|---|---|---|
| 3752 | 3754 | $(x+y,x-y,x+y+2z)$ | $(2,2,2)$ |
| 3756 | 3757 | $(x+y,x-y,z)$ | $(2,2,1)$ |
| 3766 | 3768 | $(x,y,z)$ | $(1,1,1)$ |

Replace the original coordinates $(t,h)$ by $(1-t,(t-h)/2,(t+h)/2)$ for S and by $(1+t+h,-t,-h)$ for D. Layouts 3758 and 3760 are the respective images of 3752 and 3754 under $(x,y,z,t,h)\mapsto(x,z,-y-z,t,h)$. The [exact check](saturation.py) verifies all point sets. These transformations are invertible modulo every odd integer since their determinants in independent coordinates are signed powers of two. An affine change with translation $b$ shifts a sum of $p-1$ terms by $(p-1)b$. Thus it suffices to cover all spatial targets and all transverse targets whose coordinates sum to $-1$ modulo $p$.

## Matching signs and center counts

Call the axial slots centers. Choose the unique even representative of each spatial target residue in $[-(p-1),p-1]$. Reflect spatial axes and permute them, **carrying the axial pairs with their axes and transforming their signs**, so the representatives satisfy
$$
 0\le r_1\le r_2\le r_3\le p-1.
$$
The transverse indices stay fixed because all axes use the same triangle.

Suppose a transverse target has two representations with center counts $e$ even and $o$ odd, both between zero and $p-1$, with $e+o\le p$. Then one also meets the spatial target.

* If $r_2\le p-1-e$, put the $e$ centers on axis 3. The $p-1-e$ cube slots can supply $r_1,r_2$ independently.
* Otherwise evenness gives $r_2\ge p+1-e>o$. Put the $o$ centers on axis 1. The $p-1-o$ cube slots can supply $r_2-p,r_3-p$, both odd and of magnitude at most $p-1-o$.

On the chosen axis $i$, the $n$ centers give $n+1$ distinct sums $n b_i+j(a_i-b_i)$, $0\le j\le n$. The $m=p-1-n$ cube slots give $m+1$ distinct sums $2j-m$, $0\le j\le m$. The two step sizes are units. The first set and the target minus the second must intersect since their sizes sum to $p+1$. This includes $m=0$. All spatial choices are independent of the transverse choices within each kind of slot.

## Two transverse representations

Take least nonnegative representatives of the transverse target. Their sum is $p-1$ or $2p-1$. In the first case use only cube slots, with those three multiplicities. Each spatial coordinate then has all $p$ residues available. Assume the sum is $2p-1$.

**Shifted triangle.** Write the target as $(u,v,w)$ with the positively shifted index first and $v\ge w$. Set
$$
  e=2(p-v),\qquad o=\max(1,p-2w).
$$
Here $2v\ge p$ and $w\ge1$, so the counts are in range. If $o=1$ then $e+o\le p$. Otherwise $e+o=3p-2(v+w)=2u-p+2\le p$.

With $n$ centers, subtract their shifts. The remaining entries are $u-n,v+n/2,w+n/2$ modulo $p$. For $n=e$ the second entry vanishes. For $n=o$ and $w\le(p-1)/2$ the third vanishes. In either situation the three least residues sum to $p-1$ since their sum is $-1$ modulo $p$ and at most $2p-2$. In the remaining case $o=1$ and the residues are $u-1,v-(p-1)/2,w-(p-1)/2$, again nonnegative with sum $p-1$. Use these multiplicities of the three unit vectors across all slots and add the shift to the designated center slots.

**Doubled triangle.** The three transverse indices may be permuted freely. Write the target as $A\ge B\ge C$, and put $a=p-A$, $b=p-B$. Then $1\le a\le b$ and $C=a+b-1$. If $b\ge2$, choose $n=a$ or $a+1$ centers, all with negative coordinate at the first index. The residual cube counts are
$$
   n-a,\qquad B-n,\qquad C-n.
$$
They are nonnegative and sum to $p-1-n$. The two choices have opposite parity and sum to $2a+1\le p$, since $a+1\le C\le A=p-a$.

If $b=1$, the target is $(p-1,p-1,1)$. One center with negative coordinate at the first index leaves $(0,p-2,0)$ cube slots. Alternatively use $p-1$ centers with negative coordinate at the third index. Their sum is exactly the required residue triple. This finishes the covering proof.

## Why this excludes a rational extension

Suppose an enlarged configuration with one additional rational point were unit. Clear denominators by a single integer dilation and work with sufficiently large primes $p$ avoiding that factor. The old points still cover all targets in $p-1$ slots. Target the negative of the new point and append that point, obtaining a nonconstant sum of $p$ terms divisible by $p$.

For completeness, the ordinary average $q$ is integral. On its support $S$, choose $s\in S$ and write $L=\langle x-s:x\in S\rangle_{\mathbb Z}$. Then $p(q-s)\in L$. The torsion subgroup of $\mathbb Z^5/L$ is finite, and there are only finitely many supports. Choose $p$ avoiding every such torsion order. Then $q-s\in L$, so $q$ is an integer affine combination on the same support as its strictly positive rational average. This contradicts the unit property.

Run `python3 -B saturation.py` alongside `layouts.txt` for the layout equalities and a separate arithmetic check of both transverse schedules and the displayed amplitudes for odd moduli 3 through 63. The general argument above is a written proof.
