# Eleven halfspace bounds from flat covers

Let a unit set lie in a closed halfspace through zero in the four-dimensional ternary cube. Assume the bounds of two points per line, four per affine plane and nine per affine three-flat. **At most 21 labels occur**, except that the normal (1,1,1,1) needs a separate argument. This note covers the other eleven cases.

A nonzero form puts the selected points on its nonnegative side. Fix the signs of that form on the remaining ternary vectors, choosing either sign in case of a tie, always keeping the inequalities weak. The cone of forms satisfying those inequalities is nonempty beyond zero and pointed because the cube spans. Choose an extreme ray. At least three independent ternary vectors are orthogonal to it, since otherwise sufficiently small perturbations in opposite directions independent of the ray would both remain in the cone. Thus we need only form signed minors of triples of ternary vectors. Dividing by the gcd and permuting and reflecting coordinates gives the twelve sorted nonnegative normals in [the integer replay](half.log).

Write (a,b,c,d) for the coordinates of a point, and H for the sites with nonnegative dot product with the given normal. A list of affine flats covering each site of H at least r times gives an upper bound by adding the capacities of the listed flats, repeats included, and dividing by r.

* For normals 0001, 0112, 1113, 1123, 1124 the layers d=0 and d=1 contain at most eighteen points together. In the remaining layer d=−1 at most three sites occur. For 1234 there are four sites there, but three of them form a line.
* For normals 0011 and 0111 let k count the nonzero entries and let s be the sum of those k coordinates. For each such coordinate use its zero layer once and its positive layer twice. Add two copies of s=0 and one of s=1. A site receives k+s incidences before the three added layers, so at least k+2 after them. The cost is 9(3k+3), strictly below 22(k+2).
* For 1122 take the four hyperplanes d=0, d=1, c=1 and c+d=0, the plane (c,d)=(0,1), the point (1,1,−1,0) once and the point (1,1,0,−1) twice. This covers every site twice for cost 43.
* For 1223 take the three hyperplanes d=1, b=1 and b+d=0, the planes (c,d)=(1,0) and (b,d)=(0,1), and the line (b,c,d)=(1,0,0). Add two more lines b+c=d=0 with a fixed at zero or one. Finally use two copies of (1,0,1,−1). This covers every site twice for cost 43.

## The 1112 cover

Put s=a+b+c. Each of the 47 sites is covered at least nine times by these flats.

1. Fourteen hyperplanes. Use six copies of d=1, five of d=0, and one of x=1 for each coordinate x among a,b,c.
2. Sixteen planes. Use d=s=0. For each x among a,b,c add the three planes
   * x=0, d=1
   * x+d=0, s−x+d=0
   * x=1, s−x+d=0.

   For each of the six ordered choices of different coordinate indices x,y among a,b,c add the plane x=1, y+d=0.
3. Seven individual points. Take the distinct permutations of the first three coordinates of (−1,0,0,1), (0,1,1,−1) and (1,1,1,0).

The total cost is 14·9 + 16·4 + 7 = 197. Hence nine times the size is less than 198, proving the bound. [The checker](half.py) verifies each of the covering inequalities directly by substitution with ordinary integers. It requires only the Python standard library and enabled assertions.

~~~bash
set -eo pipefail
python3 -B half.py | diff - half.log
~~~
