# How a proposed 43rd point supplies its own rejection certificate

Let X be one of the 54 cube types in [standard coordinates](CLASSIFICATION.md). For any rational point q outside X, one can exhibit **at most seven old points** such that adjoining q to those points alone already violates the unit test. The witness does not depend on prior knowledge of the facets of the enlarged hull.

* [Lean theorem](../lean/TetraStereo/Combinatorics/TernaryLocalCover.lean) for any finite integral configuration with sparse modular coverage.
* [Written proof of that input](SATURATION.md) for all 4,096 colorings, using k=7.
* [Certificate generator](cube_obstruction.py) and [independent integer identity check](check_obstruction.py).

## Why a fixed small set must exist

Let q=v/t, with v integral and t a positive integer. Use primes p not dividing t, and choose p−1 old labels summing to −q modulo p, with positive multiplicities nₓ on a set S of size at most seven. The vector

    y = (q + ∑ nₓ x)/p

lies in (1/t)ℤ⁵ and in a fixed bounded convex hull. There are only finitely many possible pairs (S,y). Thus two distinct primes p,p′ yield the same pair. Take integers u,u′ with up+u′p′=1. Combining the two equations gives

    y = (u+u′) q + ∑ (u nₓ + u′ n′ₓ) x.

The coefficients are integral and sum to one. Either of the two original equations gives a positive rational average on exactly the same labels. This is the forbidden pair of representations. Lean proves the implication using the contrapositive, taking a common prime threshold over all subsets of size at most k. That proof permits a different supporting set at every prime.

## How to compute one directly

The [constructor](cube_cover.py) works for composite odd moduli too. This gives a faster route that never needs to find a prime. Reduce the fraction and use

    H = 2, 4, 8, …       p = 1+tH       target = H v.

The target equals −q modulo p since tH ≡ −1. For consecutive moduli p and p′, **2p−p′=1**. As soon as S and y agree, the signed coefficients are one on q and 2nₓ−n′ₓ on old labels.

**Termination.** Along this sequence every count produced by the constructor is eventually an affine function of H with dyadic rational coefficients. To see this, start with the integer affine inputs. Comparisons, sorting with fixed tie breaking, sums and differences preserve this property. Parities of eventually integral dyadic affine expressions stabilize along powers of two, so halving with either rounding convention does too. Reduction modulo 1+tH eventually subtracts a fixed multiple of that modulus, since a quotient of affine expressions is eventually monotone with a finite limit. Multiplication by the modular inverse of two immediately followed by reduction is just halving after adding one modulus in the odd case. Products of slot counts with modular shifts have this same form after distributing the fixed integer factors. The number of branches and cuts is bounded. Therefore the support stabilizes. Each coordinate of y then has a finite limit and belongs to the discrete lattice (1/t)ℤ, so y stabilizes as well.

## Worked rejection

Use face colors 11,22,33 in axis order. Try q=(4,−5,7,8,−13)/3. The [replay](check_obstruction.log) returns y=(4,1,1,2,−1)/3. The middle column is divided by 25 and the last column is used as written.

| Point | Positive count | Signed coefficient |
|---|---:|---:|
| q | 1 | 1 |
| (0,0,−1,−1,1) | 3 | −1 |
| (0,2,−1,−1,1) | 2 | 2 |
| (0,2,−1,1,1) | 3 | −1 |
| (2,0,−1,1,1) | 1 | 1 |
| (2,0,1,1,−1) | 14 | −2 |
| (2,0,1,1,1) | 1 | 1 |

Both columns give exactly y. No floating-point separation test is needed. To reproduce this example, run the following from this directory.

~~~python
from cube_obstruction import obstruction
print(obstruction((1,1,2,2,3,3), (4,-5,7,8,-13), 3))
~~~

**Search consequence.** If a proposed construction keeps q and deletes old labels, it must delete at least one old label in every such certificate. This supplies necessary deletion constraints. It leaves open whether a larger set avoiding the templates exists.

