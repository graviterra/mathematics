# Graviterra | The same operator in two realizations

[Main Lean theorem](formal/TetraStereo/Gaussian/ScalarIntrinsic.lean) · [Proof by averaging](DIRECT.md) · [Verification ledger](formal/README.md) · [Proof guide](INDEX.md)

**The observations do not determine which operator is ordinary scalar multiplication.** The distinction disappears even if every individual observation must stay in place, with its rank unchanged. The result holds on the original space of vectors.

## The three statements to read together

Let $W$ be the rational function quotient in the seven-reading construction. At depth $N$ use $2N^4$ exterior slots and a component for each of the $168$ invertible binary frames. Let $U$ be the tensor action of $v\mapsto v+2f$ with $f,r$ fixed. Write $M_c$ for ordinary multiplication by $c\in\mathbb Q_2$.

1. **Separation.** For every $c$, the map $M_c-U$ is bijective. Its normalized image rank is one. Its kernel consists of the zero vector. The same assertions hold for $T-U$ for every total operator $T$ whose graph is an observation, and for every central operator in the full arithmetic table. Even an observed partial graph agrees with $U$ only at zero.
2. **Exchange.** Outside one countable set of $c$ there is a rational linear involution $J$ of $W$ interchanging $U$ and $M_c$ by conjugation. Every weighted cut and every rational construction and rank limit of these cuts is fixed as an actual subspace in every finite arity. The same $J$ commutes with the literal frame permutations.
3. **Reversal of roles.** Use $J$ to assign arithmetic coordinates to the very same vectors. In these coordinates $U$ is multiplication by $c$, central in the transported arithmetic table. The former $M_c$ is now noncentral. In the original table the roles were reversed. The two arithmetic tables are different, although the observations and their assigned ranks coincide.

The quantifiers matter. The distance in part 1 holds for **every** scalar. For part 2 one chooses $c$ first outside the exceptional set and then obtains a single $J$ that works for every observation. The symmetry is rational linear. It cannot commute with the entire ordinary field, since then it would fix $M_c$ and could not exchange the two distinct operators.

## Where the proof makes the connection

The elementary obstruction to centrality is the exact identity $LUL^{-1}=U^3$. The same $L$ preserves all score cuts. It makes $U,U^3,U^9,\ldots$ indistinguishable by the ranks of old tests. These powers have pairwise invertible differences. One can turn this into two very different consequences.

**For separation**, intersect a partial graph $P$ with the graphs of these powers. At finitely many distinct powers the sum of intersection ranks is at most one. This follows by charging each kernel to an increase in the rank of its input projection. A zero-input test supplies the comparison rank zero because $P$ is single-valued. Since all the ranks are equal, they all vanish. Strict increase of rank under proper inclusion turns this into literal trivial intersection. [Graph estimate](formal/TetraStereo/Gaussian/ScalarGraph.lean) · [Rank and bijectivity](formal/TetraStereo/Gaussian/ScalarFullRank.lean)

**For exchange**, the ranks of finite tests in one variable have bounded total variation away from a common generic value. The infinite orbit forces that value at the shear. Average the two-variable tests over the same square of ordinary integers in the two orders. This gives identical unary test ranks in both orientations of $(U,M_c)$, first for countably many tests and then by continuity for the full observation diagram. [Two-variable estimate](formal/TetraStereo/Gaussian/ScalarRows.lean) · [Countable exceptional set](formal/TetraStereo/Gaussian/ScalarDirect.lean)

That still leaves a logical step. Equality of ranks does not identify vectors. The arithmetic quotient has compact systems of compatible cosets and an abundance of independent readouts in every nonzero predicate. These allow partial matches of vectors to be extended in both directions. Doubling makes the matched change of variables an involution. A second simultaneous matching identifies the arithmetic space with its square and transports the involution back. [Self-doubling](formal/TetraStereo/Gaussian/HatDouble.lean) · [Transport to the original vectors](formal/TetraStereo/Gaussian/ScalarInvolution.lean) · [Reversal](formal/TetraStereo/Gaussian/ScalarRealization.lean)

## Exactly what is observed

At stage $N=n+1$ the module $E_N$ uses $\mathbb Z/2^N$. Vectors before quotienting are sequences of arbitrary functions $E_N^N\to E_N$. Divide the logarithm of the size of each image by $\log |E_N|$. Two vectors coincide if the difference has normalized log image tending to zero along the chosen cofinal ultrafilter. The corresponding arithmetic predicates are the images of functions valued in stage subgroups. [Model](formal/TetraStereo/Gaussian/HatLength.lean) · [Predicates and separation](formal/TetraStereo/Gaussian/HatLabel.lean)

The recursion orders a monomial by three bits $(r,\mathrm{active},f)$. Its occupancy in the requested order is $(\mathrm{active}\mathbin{\mathrm{xor}}f,f,r)$. The [occupancy lemma](formal/TetraStereo/Gaussian/ScalarOccupancy.lean) implements this permutation and the factor $1/\sqrt{2N^4}$ exactly. The tests use all real coefficients, including the zero score, and include equality at the threshold. The [frame action](formal/TetraStereo/Gaussian/ScalarRegularAction.lean) uses the component $h^{-1}x$ for an input $x$ in component $h$.

The proof allows **more** observations than the seven-reading problem requires. The bare family in [ScalarObserved](formal/TetraStereo/Gaussian/ScalarObserved.lean) allows an arbitrary invertible eight-dimensional adapted frame with score $a s_1+b s_2+c s_3$ on the three signed occupancy bits, separately on each component at each depth. The larger diagram used for the proof also contains all partial frame selections. The original covariant cuts form a subfamily. Fixing the larger diagram and proving separation from its graphs both imply the corresponding statements for the requested smaller one. Their centers need not coincide.

The countable catalogue comes from binary reductions of the bases and rational weights. The quantitative [approximation theorem](formal/TetraStereo/Gaussian/ShearDense.lean) bounds the rank distance in arity $k$ by $26k/d$ for a rational approximation parameter $d>0$. [Freezing the coefficients](formal/TetraStereo/Gaussian/ShearFrozen.lean) and [reducing the frames](formal/TetraStereo/Gaussian/ShearCatalogue.lean) extend this to depth-dependent data. This proof requires no central limit theorem.

## What the closed theorem says

In [ScalarIntrinsic](formal/TetraStereo/Gaussian/ScalarIntrinsic.lean), `Seven.main` has as its only inputs a cofinal ultrafilter and proof of cofinality. `Seven.avoid` allows a further countable exclusion. `Seven.unconditional` constructs a cofinal ultrafilter and a pair $(c,J)$ and asserts the exchange and the gap for that same pair. The field is defined as the fraction field of compatible residues modulo $2^n$. It does not rely on a conversion to a separate library implementation of the $2$-adics.

The main theorem does not identify the smallest possible exceptional set. Nor does it require the chamber classification, a claim that $B=\mathbb Q$, or the distributional statement that gives the cuts their Gaussian name. The [stronger field description](CONJUGACY.md) and [remaining coefficient question](EXACT.md) should be read separately.
