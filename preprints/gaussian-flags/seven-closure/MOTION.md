# A map invisible on all the flags is far from every scalar

**Written consequence.** In the [seven-reading model](SEVEN.md) there is a rational linear automorphism $U$ that preserves every designated weighted cut and every finite matrix construction from them, while
$$
                \dim\operatorname{im}(U-\lambda I)\ \ge\ 1/4
                \qquad(\lambda\in\mathbb Q).
$$
Here dimension means the normalized rank of the distinguished image, and $U$ acts diagonally on each finite power. This statement concerns an explicit change of lift. The two canonical maps in [the earlier separation result](previous/SEPARATION.md) have different definitions.

## Use the actual discrepancy

Use the integral basis
$$
 v=(-1,-1,1),\qquad f=(0,1,-1),\qquad r=(0,0,1).
$$
Its determinant is a unit. Send $v$ to $v+2f$ and fix $f,r$. Denote this shear by $h$. It reconciles the two oriented representatives of the seventh flag and reduces to the identity modulo two.

Use $U_n=(\bigwedge h)^{\otimes m}$ in each of the 168 summands. Composition on the values of [representative functions](REALIZATION.md) gives an automorphism $U$ of the rational space. At a finite stage it preserves image cardinality. Its inverse is induced by the inverse shear. The [strip estimate](DIGITS.md#4-labels-and-arbitrary-weights) applies to every weighted cut in every summand, since $h$ fixes the binary basis. Thus each limiting cut is invariant. All sums, intersections, rational images and preimages commute with this common change of basis.

## Measure an off-diagonal block

In the first exterior slot take the input span of $v,v\wedge r$, and project the output onto the span of $f,f\wedge r$ along the remaining monomials. Leave every other slot unrestricted. The identity contributes zero between these two spans. For integers $a,b$ with $b\ne0$, the corresponding block of $bU_n-aI$ is $2b$ times an isomorphism on a free module of one quarter the ambient rank. Its normalized image length is
$$
           \tfrac14\max(0,1-v_2(2b)/N).
$$
This is a lower bound for the length of the whole image. It applies separately in each summand.

The image of $bU-aI$ equals the hat of these whole stage images. Indeed a function valued in the stage image lifts pointwise, and applying the stage operator to a function of negligible image cannot increase its number of values. The limiting rank is therefore at least $1/4$. Finally multiplication by $b$ is invertible in the rational space and preserves every rational subspace, so the same bound holds at $\lambda=a/b$.

In particular a relabelling and its composite with $U$ agree on every designated flag while remaining separated as maps, even up to scalars. The distinction between equality on flags and equality of operators is realized inside the solution.

## An exact distance to the generated subspaces

There is a consequence for the choice of ambient lattice. Take all hats as in [the realization](REALIZATION.md), and let $J$ be the hat of the first-slot input span just used, with all other slots unrestricted. In every summand it has rank $1/4$. The indicated projection vanishes on $J$ and has rank $1/4$ on $UJ$ in the limit by the same block computation at $b=1$. Its graph and kernel are distinguished by the pointwise lifting argument above. Hence $J\cap UJ=0$ and $\rho(J,UJ)=1/2$.

Every subspace $S$ generated from the designated cuts by the permitted operations, including every rank limit of such subspaces, is fixed by $U$. Since $U$ is a rank isometry,
$$
                1/2\le\rho(J,S)+\rho(US,UJ)=2\rho(J,S).
$$
Equality is attained at $S=0$. Thus $J$ has distance **exactly $1/4$** from the generated subspaces of arity one. The full ambient lattice fails the corresponding density condition. One can restrict to the rank closure of the generated subspaces in every arity. Continuity of operations and metric completeness keep the seven-reading result valid there. This last observation does not supply the other arithmetic data.
