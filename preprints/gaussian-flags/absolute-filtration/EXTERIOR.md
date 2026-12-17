# The same seven readings over two fields

This experiment tests whether the bound in [the seven-point theorem](GAP.md) suffices to recognize a valid extension. It also shows why a reduction at the prime 2 can be decisive. The model here describes **one threshold at a time**.

Take the seven nonzero binary vectors in dimension three. For each vector $v$ let its step space be the ideal $v\wedge\Lambda V$ of the exterior algebra of a three-dimensional space $V$. Compare the binary field with the rational field using the same zero-one columns. At a fixed $0<q<1$, assign each dimension in exterior degree $k$ mass $q^k(1-q)^{3-k}$. Work in the graded subspace lattice, where this weighted rank is modular and has total mass one.

In a basis containing $r$ independent vectors, the intersection of their ideals has mass $q^r$ and their sum has mass $1-(1-q)^r$. Indeed the basis monomials must contain all or at least one of those vectors. The sum depends only on the linear span. The intersection is the space killed by wedging with every generator, so it too depends only on that span. This proves the formulas also for dependent lists of rank $r$.

**In characteristic two** every binary line has rank two and every outside point extends it to a basis. Both defects vanish and the outside independence identities hold. At $q=1/2$ the rank is just dimension divided by eight. This is the same exterior algebra that comes from [the old degree filtration](LINEAR.md).

**Over the rationals** six binary lines still have rank two, but the line with columns $110,101,011$ has determinant $-2$ and rank three. For each other binary line some pair of its vectors have disjoint support and their ordinary sum is the third. Every binary basis remains independent since its determinant is odd. Randomize the assignment of the seven columns by a uniform binary basis change and take expected dimension. This is a direct sum over 168 equally weighted copies. Each line is now the exceptional line with probability $1/7$.

The single ranks, pair ranks and independent triple ranks are all correct. On the three points of a line, averaging gives
$$
  \alpha=\frac{q^2(1-q)}7,\qquad
  \beta=\frac{q(1-q)^2}7.
$$
In particular at $q=1/2$ the sum **equals $1/28$**. This coincidence does not prove sharpness. Test the intersection of the line meet $B_l$ with an outside point. In each ordinary copy the dimension is $q^3$. It is also $q^3$ in the exceptional copy since the top exterior power lies in every point ideal. Independence would require $q\dim B_l$. The excess is
$$
 q^3-q\dim B_l=\frac{q^3(1-q)}7 .
$$
The corresponding excess for the line sum is $q(1-q)^3/7$. Both are **$1/112$** at the median. Thus this rational lift fails (A2) despite matching all individual and pair observations and attaining the scalar lower bound at zero. Testing a whole line against an outside point detects what the bound alone misses.

The determinant also appears without exterior algebra. The integer columns of the exceptional line generate precisely the triples of even coordinate sum, since the index is two and each column has even sum. The obstruction is concentrated at the prime 2. This gives a small exact test for proposals to transport binary information to rational geometry.
