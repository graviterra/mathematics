# Four directions per reading give error 1/2

**Graviterra · Internal research note · 18 December 2026**

There is an exact-independence model over the rationals whose worst signed frame error is **1/2** in variance-one units. It attains the optimum for the count-based exterior models defined below, including nonlinear scoring. This improves the [one-direction optimum of 12/7](RESEARCH.md#2-sharp-result-for-rank-one-exterior-slots). The unrestricted infimum is still unknown.

Three fair bits have seven nonempty parity readings. Any three that determine the bits are a frame. The goal is to give each reading a nested family of subspaces with a numerical score, making the three-score total agree between frames while keeping independent blocks exactly independent. A high score selects a smaller subspace. In a basis adapted to two totals, take their mean squared difference. The largest such discrepancy over frame pairs of either common sign is $D$. See the [full signed problem](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/nested-geometry/CRITERION.md).

## The link between the two research programs

The [spin work](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/TetraStereo/Combinatorics/UniversalSpinUnitary.lean#L137) puts multiplicities back into the symmetry test. The [finite independence criterion](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/rational-approximation/INDEPENDENCE.md) lets us recover multiplicities of whole marked systems, separately in each division. That suggested changing the number of directions attached to a reading. There is a specific reason to try four. The [four-error inequality](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/nested-geometry/WEIGHTED.md#2-a-rank-inequality-with-unequal-dimensions) allows a loss of just one dimension per line when each point has four directions. We can make all seven lines attain that bound simultaneously.

## Construction

Label points $p$ and dual points $u$ by nonzero three-bit words. A point is on line $u$ when $u(p)=0$ over the binary field. All spaces and matrices below are rational. A basis matrix for a subspace has its basis vectors as columns.

1. Take the six coordinate rows in dimension six followed by the all-ones row. For each line $u$, take the three rows indexed by its three points. Let $R_u$ be a three-row basis of their annihilator.
2. At each point $p$, stack the three $R_u$ with $u(p)=0$. The resulting nine-by-six matrix has rank five. Its left nullspace has dimension four. Insert a column basis of that nullspace into the four columns labelled by $p$ of a zero matrix $H$ with 21 rows and 28 columns. The nine rows used are the three line blocks through $p$.
3. The resulting $H$ has rank 15. The six relations between its rows are visible by stacking the seven $R_u$ and transposing. Use a row basis of the nullspace of $H$ as a quotient map $Q:\mathbb Q^{28}\to\mathbb Q^{13}$, so $QH^\mathsf{T}=0$. Let $A_p$ be the image of the four columns at $p$.
4. Let $B_u$ be the annihilator of the sum of the three $A_p$ on line $u$. With the specific bases in [matrices.json](matrices.json), every $B_u^\mathsf{T} A_p$ is the zero matrix on the line and has determinant $1$ or $-1$ off it. The [Lean certificate](FourDirections.lean) computes the zero tests and the four-by-four Laplace determinant formula for the stored integers.

The small input consists of fourteen matrices of size $13\times4$. In the JSON file matrices are listed by rows. The Lean lists store them by columns. The [replay](four.py) reconstructs them from the seven simplex rows.

## Why independence holds at every matrix size

For $u(p)=1$, put $W=\operatorname{ann}(B_u)$ in the 13-dimensional space $V$. The pairing matrix is invertible, so $V=A_p\oplus W$. Every positive plane direction indexed by $i$ with $u(i)=0$ lies in $W$. Every dual plane direction indexed by $j$ with $j(p)=0$ annihilates $A_p$. Both follow from the zero pairings. The outside pair $p,u$ acts on the first summand alone.

On the full exterior algebra, dimension $2^{13}=8192$, score a positive singleton by the sum of four fair inclusion signs in its four-dimensional space divided by two. The positive threshold cuts use the filtration by the number of factors in $A_p$. For the dual score use the opposite sign on the number transverse to $\operatorname{ann}(B_u)$, or equivalently the complemented monomial convention on the dual exterior algebra. Every frame splits into three four-dimensional spaces and one unused dimension, since the three corresponding duals pair block diagonally with invertible diagonal blocks. Uniform monomials give independent centered variance-one scores and the three exact opposite scores.

For each division the identity $\Lambda V\simeq\Lambda A_p\otimes\Lambda W$ puts every plane marking on one factor and every outside marking on the other. Rational matrix images, inverse images, sums and intersections preserve this separation, by choosing a basis of the unused factor. The array satisfying both sets of linear tests is the tensor product of the two solution spaces in their respective factors. Dividing dimensions by the ambient dimension gives the exact product rule. This proves (A2) for arbitrary finite arities in the signed singleton language. The splittings may differ between divisions.

## The exact error

On either side a total is the equally weighted inclusion score for a 12-dimensional span. Distinct frames give distinct hyperplanes in dimension 13, as checked in [the rank replay](four.log). Choose a basis of their 11-dimensional intersection and one extra vector for each hyperplane. Eleven signs cancel, leaving the difference of two independent fair signs divided by two. Thus every distinct comparison has mean square

$$
D=\frac{1+1}{4}=\frac12.
$$

The dual computation uses the same change of basis in the dual, followed by complementary monomials. There are 378 unordered pairs on each side. The height of each singleton is distributed as a centered scaled binomial with probabilities $1,4,6,4,1$ divided by 16. Repeating the system independently with inverse square-root normalization gives Gaussian marginal limits and retains this exact error. The one-slot distribution itself is finite.

## Optimality with arbitrarily many slots and nonlinear scores

Here is the precise class. Slot $j$ has a finite rational space with $m_j>0$ directions per point and per dual point. The pairing is zero on incidence and nonsingular off incidence. Take the tensor product of the full exterior algebras. A common coordinatewise nondecreasing function of the **counts per slot** gives each positive score. The negative functions are their opposites on complementary counts. Normalize each positive score to variance one. This allows arbitrarily many slots and levels, arbitrary finite dimensions, and interactions between slots. It requires symmetry under permutations of a reading's bits inside each slot. Unequal weights on nested subspaces inside a slot, or general rational markings, go beyond this statement.

### The linear constraint

In one slot suppress $j$ and put $e_L=\dim(A_x+A_y+A_{x+y})-2m$ for each binary line $L$. Any two points split directly and every outside point misses the whole line span by the dual pairings. Projecting $A_z$ into the quotient by the other two members of its line has rank $e_L$. The four-error argument gives

$$
m\le e_{gdz}+e_{gey}+e_{gfx}+e_{dxy}
$$

for each ordered binary basis $x,y,z$ with $d=x+y,e=x+z,f=y+z,g=x+y+z$. For clarity, in $A_g$ impose membership in $A_d+A_z$, $A_e+A_y$, and $A_f+A_x$. The three decompositions are unique. Impose also that the $A_d$ component lies in $A_x+A_y$. These restrictions cost at most the four indicated losses. A surviving $v$ is now in $A_x+A_y+A_z$. Its $A_e$ component lies in $A_x+A_z$ because $A_y$ misses the line through $x,z$. Likewise its $A_f$ component lies in $A_y+A_z$. In the direct sum of the frame the three pair components therefore sum to $2v$. But $A_g$ misses the line span $A_d+A_e+A_f$, forcing $v=0$. Averaging over the 168 ordered bases gives

$$
\frac17\sum_L e_L \ge m/4.
$$

### Why nonlinear scores pay the same bound

Fix a line with points $p,q,r$ and compare the pair sums $P_p+P_q$ and $P_r+P_q$. A common outside point extends each to a frame. Adding it on both sides leaves the error unchanged by tensor separation.

In each slot take the associated graded for the filtration by the number of exterior factors in $A_q$. Its degree $k$ piece is $\Lambda^k A_q\otimes\Lambda(V/A_q)$. Passing to the associated graded cannot increase squared error. Marginal dimensions are preserved, and the graded space of every intersection maps into the intersection of the graded spaces. Shifting weights to nonnegative values and summing over thresholds shows that the pairing can only increase. Each side is adapted to this filtration because $A_p,A_q$ and $A_r,A_q$ split separately. Monotonicity in the counts makes each upper cut a union of upper rectangles.

In the quotient the two other supports have dimension $m$ and intersect in dimension $m-e_L$. Choose a common basis displaying this intersection. The $q$ scores cancel. Each remaining score is the same function of fair bits, with $m-e_L$ shared bits and $e_L$ independently resampled bits in this slot. Apply this in every slot.

The [ring-noise work](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/docs/research-notes/geometry/noise/noisy-cuts.md) suggests expanding the common score $f$ in orthonormal Walsh characters. A character has zero correlation with its resampled copy if its support meets the resampled set $J$. Otherwise correlation is one. Distinct characters have zero cross-correlation. The graded mean square is therefore

$$
2\sum_{S:S\cap J\ne\varnothing}\widehat f(S)^2
\ \ge\ 2\sum_{i\in J} w_i,\qquad
w_i=\sum_{S\ni i}\frac{\widehat f(S)^2}{|S|}.
$$

The $w_i$ sum to one and agree inside each slot by permutation symmetry. Write $a_j$ for their sum in slot $j$. The line error is at least $2\sum_j a_j e_{j,L}/m_j$. Averaging over lines proves **$D\ge1/2$**.

Equality forces every slot with $a_j>0$ to attain equality in the averaged linear constraint. Every ordered-basis inequality in that slot is then tight. For fixed $g$ the first three lines are the three through $g$, whereas the fourth can be any line avoiding $g$. Indeed choose $x,y$ spanning that line and set $z=g+x+y$. The four lines avoiding $g$ thus have identical loss. Any two lines admit a common outside point, so $e_L=m/4$ on all seven lines. In particular four divides the dimension of every influential point support.

Moreover a nonzero Walsh term of degree at least two would make the variance allocation inequality strict. Within each influential slot the resampled set has size $m/4$, and the basis ordering may permute those bits arbitrarily. Choose one bit of the term to resample and a different one to retain, possibly in another slot. Every other term still satisfies the inequality. Thus equality requires an additive score up to a constant. The 13-dimensional example realizes equality with the smallest possible influential slot size.

## Reproduction and limits

Run these commands in this directory with Python and SymPy. The first command emits the exact matrices on its last line.

~~~sh
python3 -B four.py
python3 -B check_bridge.py
~~~

[Kernel log](kernel.log) · [Integer pairing certificate](FourDirections.lean) · [General reduction and rank-one comparison](RESEARCH.md). The [bounded replay](replay.sh) uses a prepared TetraStereo checkout and creates an isolated build directory. After extraction set TETRASTEREO_ROOT to the checkout root. Run it without arguments first to inspect the one-module plan. The second invocation takes `--run`. The kernel checks the matrix sizes, zero pairings and determinant formula values. Independent finite rank calculations, the exterior-algebra reasoning, tensor independence and the Walsh optimality theorem have separate evidence. No unrestricted lower bound or solution with $D\to0$ follows.
