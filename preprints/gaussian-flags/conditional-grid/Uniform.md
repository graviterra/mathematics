# Thirty-five balanced readings in a single rational rank geometry

**Written construction.** On three fair bits allow every chain of equal-block partitions, in every ordering of the eight outcomes. There are 142 partitions, comprising the trivial partition, 35 balanced questions, 105 perfect matchings and the discrete partition. This includes all 30 linear charts at once. It gives the Gaussian pair laws, frame sums, relabelings, and exact independence of rational matrix constructions on disjoint coordinate blocks. Replication is considered only when the whole datum fits inside three bits. The [conditional grid](Conditional.md) proves that this particular assignment cannot be extended unchanged to all partitions.

These are restricted versions of the path operations of [*Shtukas over Spec Z*, §§3–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). Use bit units throughout. This construction uses the written [simultaneous depth theorem](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/seven-closure/DEPTH.md), including its measure and limit arguments.

## A nonlinear bit becomes a binary six-space

Take the binary vector space $E$ of even-weight truth tables on the eight outcomes modulo constants. It has dimension six. Fix any binary linear identification with $K=\mathbf F_{64}$. For $h\in E$ form

$$
 m(h)=(h,h^2,h^4)^t\in K^3.
$$

This is additive. The determinant of three columns for $a,b,c$ is

$$
 abc(a+b)(a+c)(b+c)(a+b+c).
$$

For example the polynomial vanishes on each of the seven hyperplanes by additivity, has total degree seven, and has coefficient one at $ab^2c^4$. It follows that every independent binary triple remains independent over $K$.

A balanced question $h$ is assigned $K m(h)$. A matching is assigned the $K$-span of the columns of any two of its three balanced coarsenings. The third column is their sum. No other question lies in that plane, by the determinant calculation. Different matchings give different planes because the three coarsenings determine the four cells. Assign zero and the full space to the extremes. On restriction of scalars to $\mathbf F_2$, dimensions are six times the bit entropy. The assignment preserves inclusions. Any three questions encoding the eight outcomes bijectively give three complementary six-spaces.

For two different bit spaces the intersection dimension is zero. A bit meets a matching plane in dimension six for a coarsening and zero otherwise. Two distinct matching planes always meet in binary dimension six. These values are unchanged by any permutation of the outcomes. The [finite replay](check_grid.py) checks the tables and all 840 unordered frames directly over the binary space of dimension 18.

## Passing to flags

A uniform chain loses one bit per rank step, with simultaneous losses allowed. Repeat a weight $b$ for six binary directions, each with weight $b/\sqrt6$. Apply the binary depth theorem in dimension 18. An adapted basis is used for each chain. Two chains have a common adapted basis, so their score pairing is determined by the table of dimensions of intersections of prefix subspaces. The factor of six cancels. The law on a common chain is the required centered Gaussian with the entropy covariance. Every pair has a centered Gaussian law, including degeneracies. Weights may be negative. For paths comonotone on a smaller common support, choose the adapted basis in that block first and append zero weights. Sorting after the extension could destroy comonotonicity.

For a product of disjoint coordinate factors, use one question per one-bit factor and two independent questions on a two-bit factor. They extend to a frame. On the two-bit factor the three questions give the two axes and their diagonal over $K$. Every uniform product partition in these coordinates corresponds to the direct sum of its constituent subspaces. This follows by inspecting the possible ranks zero through three, with rank two given by the common cells of two independent questions. A zero weight on a complementary block gives the support extension, including for negative thresholds. Thus a sum on disjoint supports uses concatenated weights and is the filtration sum in the common splitting. Scaling is immediate. A common time shift on a support shifts every direction there equally, preserving distances by the same adapted-basis formula.

## Exact relabeling and independence

An arbitrary permutation of eight outcomes need not act by one linear map of $K^3$. Take a regular direct sum with a summand for each permutation $g$, using the assignment for $g^{-1}x$ in that summand for path $x$, and divide ranks by the number of summands. Left translation now acts exactly. Every pair law agrees across all summands by the prefix intersection table. Thus the average has the same Gaussian law.

For the matrix independence identity, a nontrivial tested coordinate block has one or two bits. In each summand the whole relabelled product chart is a binary change of basis of a fixed block model. In the two-bit plane use coordinates $m(h_1),m(h_2)$ and $m(h_1)+m(h_2)$, with the remaining question as complement. A one-bit block uses its axis and the full complementary span. These coordinates identify all supported paths of that block at once. The integral lift comparison in the depth theorem therefore gives the same limiting dimension for each fixed rational expression supported on that block in every summand. Within a summand disjoint blocks have exact product dimension by that theorem. The average of these products is the product of the averages because both factors are constant across summands. A block with empty support has only scalar cuts and gives the trivial case. This proves exact independence for the allowed matrix constructions, including their rank limits. It avoids assuming that arbitrary averages preserve independence.

## Replications internal to three bits

A factor of size at least two cannot be copied twice. If present it has multiplicity one, and every other nonempty factor must also have multiplicity one. The individual block bijections then extend to a single permutation of the eight outcomes, using any bijection on the remaining coordinates. The regular action preserves the tested rank.

Otherwise all nonempty factors are single bits. In any column their scores are signed scalar multiples of the same three independent standard normals in the fixed coordinate splitting. Replacing each bit by a normalized sum of disjoint copies preserves the entire joint Gaussian vector of column scores. To see why this suffices for matrix tests, partition the splitting by all the cut indicators. On each cell the rank contribution is the cell mass times the rational rank of the submatrix of active columns. This is the coordinate-basis calculation at the finite depths, where each fixed rational submatrix has limiting rank equal to its rational rank by integer normal form. Gaussian continuity gives convergence of the finitely many cell masses, with constant columns handled literally. Hence the column test is unchanged.

## Boundary

Two distinct matching planes in this construction always have normalized pairing one, even when two edges agree. The nonuniform partitions with entropies $3/2$ and $5/2$ would force the pairing to be $3/2$ in that case. The construction succeeds for uniform paths and already fails that specific extension test. The higher-rank [obstruction](Obstruction.md) explains why adjusting the dimension of a single subspace per question cannot close this gap.
