# The projected tables with twenty labels

[Entry point](../lean/TetraStereo/Combinatorics/LiftZEight.lean) · [Mass-20 reduction](../lean/TetraStereo/Combinatorics/LiftZRest.lean) · [Earlier filters](solid/FILTER.md)

The twenty-label case has two possible source models after the earlier filters. Model 8 is the integer tetrahedron of side three. Model 10 is the pyramid with ground triangle of side four, middle triangle of side two and a single apex. These are one-based model numbers. Both models are studied with the same upper bounds of two labels at a point, four on a line and nine in a plane. The sum of every coordinate on a nine-label proper plane must be divisible by three.

## The pyramid

The caps force the entire [upper population](../lean/TetraStereo/Combinatorics/LiftZUpper.lean). The apex has weight two. The three middle corners have weight one apiece and their three midpoints have weight two apiece. All three ground edge midpoints are empty.

For any of the ground barycentric coordinates, let the five level populations be $a,b,c,d,e$. They sum to nine. The zero level has at most two labels. A third would give nine on the whole side plane, with vertical coordinate sum eight. The line cap gives $b≤4$ and the empty midpoints give $c≤2$. Write the first moment as

$$
S=b+2c+3d+4e.
$$

Substituting $d=9-a-b-c-e$ gives

$$
S=27-3a-2b-c+e \ge 11.
$$

The moment is divisible by three. Each of the three moments is thus at least twelve, and together they sum to thirty-six. Equality leaves only [two marginal populations](../lean/TetraStereo/Combinatorics/LiftZMarginal.lean), $(2,4,1,2,0)$ and $(2,4,2,0,1)$.

Four occupied sites determine each affine coordinate. Each value on those sites belongs to {0, 1, 2, 3}. The [extremal-site tests](../lean/TetraStereo/Combinatorics/LiftZAxis.lean) require an occupied ground point at level zero and another at level three or four, for each of the three ground coordinates. Along with the upper sites this leaves [sixteen scalar possibilities](../lean/TetraStereo/Combinatorics/LiftZTrial.lean). Requiring three nonconstant coordinates summing to three forces the projection, up to order, to be one base coordinate, the height and the residual to three. The base coordinate cannot reach four. [Reading the populations](../lean/TetraStereo/Combinatorics/LiftZRead.lean) then gives a single row $(2,1,0,0,1,4,2,4,4,2)$ up to the [six triangle symmetries](../lean/TetraStereo/Combinatorics/LiftZTen.lean).

## The tetrahedron

The points are the four vertices, four face centers and twelve ordered edge sites $2e_i+e_j$. Sort the vertices by the pair consisting of their opposite center weight and their own weight. For each fixed $j$, the three edge weights with second index $j$ give one column. A column lies in the plane with barycentric coordinate $j$ equal to one. The same plane contains three face centers. This yields a cap and two moment conditions whenever that cap is attained. Three further inequalities in the column come from [lines through the centers](../lean/TetraStereo/Combinatorics/LiftZFrame.lean).

[The column test](../lean/TetraStereo/Combinatorics/LiftZColumns.lean) checks the four columns together. A partial choice can stop when the sum of independent remaining column maxima falls short. Outer edges and the four face planes give additional caps and moment tests. The finite proof covers [all nine possible first codes](../lean/TetraStereo/Combinatorics/LiftZSectors.lean). The [soundness proof](../lean/TetraStereo/Combinatorics/LiftZFour.lean) and [sorting argument](../lean/TetraStereo/Combinatorics/LiftZSorted.lean) show that every eligible lift has one of four ordered population profiles.

All four centers have weight two. In one profile every ordered edge site has weight one and the vertices are empty. In the other three a single vertex has weight two. One of its three neighbors is distinguished. The three sites with second index at the occupied vertex have weights two at the distinguished neighbor and zero at the other two. The reverse of the doubled edge is empty. All other directed edge weights are one.

The four centers are an affine basis. In barycentric coordinates a site $p$ is the affine combination of the centers with coefficients $1-p_i$. Their sum is one. Thus the four projected center values determine each scalar projection. The [coefficient checks](../lean/TetraStereo/Combinatorics/LiftZAtoms.lean) and the [projection test](../lean/TetraStereo/Combinatorics/LiftZProject.lean) use this identity on occupied points. [The tally calculation](../lean/TetraStereo/Combinatorics/LiftZBuckets.lean) connects the weighted population with the actual label count.

At nineteen labels more supports become possible. The [tetrahedron](EIGHT.md) and [pyramid](CLOSURE.md#why-three-directions-suffice) have separate proofs.
