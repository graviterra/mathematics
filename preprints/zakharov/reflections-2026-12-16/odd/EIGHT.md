# Eight doubled axes force at most 42 points

Use the cycle criterion in [HEIGHTS](HEIGHTS.md). Suppose all eight signed axes are doubled, and keep their sixteen labels plus 27 labels over triples. Each axis has two heights. Call their mean its center.

Partition the 32 triples into eight blocks of four by the zero coordinate and the product of the three signs. Any two positions of a block differ in exactly two signs, so form an opposite pair at the remaining signed axis. In that link both axis endpoints are occupied. A two-cycle sum has normalized integer value strictly between 0 and 2. Thus both positions must be singletons, and their heights sum to twice that axis center. In particular a doubled triple requires that all other positions in its block be absent.

If there are r doubled triples, there are 5+r absent positions and thus 3r ≤ 5+r. So r ≤ 2. At least three blocks are full. Indeed when r=0 the five absent positions can affect at most five blocks, and for r=1,2 the absences affect at most r+(5−2r) blocks. Some two full blocks therefore have different zero coordinates.

In any full block, the six pairs split into three perfect matchings, one for each nonzero coordinate. The sum of all four heights equals twice the sum of the two signed axis centers for each of those coordinates. The two different supports of full blocks overlap and together involve all four coordinates. Hence all four sums of opposite signed axis centers coincide. There is an affine function on the four-dimensional base with exactly those eight values at the signed axes. Subtract it from every height. This preserves the unit property and the cycle criterion. Now all eight centers vanish.

All occupied positions in blocks with at least three occupied positions now have height zero, by the pair equations. Such blocks contribute at least 23 positions. In fact the r isolated doubled positions spoil their r blocks, and in the remaining blocks at most 5−2r absent positions remain. If a further block has at least two absences, count all four positions in it as spoiled. This spoils at most 4r + 4 floor((5−2r)/2) + 1 = 9 positions overall.

There are 64 directed triangles over the eight links, eight at each signed axis. Each triple belongs to exactly six triangles, two in each of three links. Nine spoiled positions can meet at most 54 triangles. An unspoiled triangle has mean zero, equal to its doubled axis center. This would give normalized cycle total 3/2, contradicting integrality. The resulting bound is independent of the assigned rational heights.
