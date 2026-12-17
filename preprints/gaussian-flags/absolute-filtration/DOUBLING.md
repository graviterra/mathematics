# The first failure of replication occurs at three columns

**Theorem for one tensor construction.** In the two-bit Gaussian flag model, duplicate a block independently and add the flags on the tensor product, dividing the grades by the square root of two. Every one- and two-column rank test for the three balanced readings survives. At three columns the normalized rank at threshold zero changes from **3/4 to 19/24**. The defect is **1/24** in every characteristic.

This is a test of one proposed extension from a single block to two copies. More general couplings and limiting constructions remain possible. The calculation is a written proof.

## The experiment

On two fair bits the three readings are the first bit, the second bit, and their sum modulo two. Each pair gives independent fair bits. In a two-dimensional vector space V over any field K use three distinct lines L₁, L₂, L₃. With coordinates chosen suitably, these are spanned by (1,0), (0,1), (1,1).

Let B and G be independent standard real normal variables and R = |G|. In the flag of reading i the high line Lᵢ has grade B + R and the quotient has grade B − R. Equivalently the level at threshold a is V for a ≤ B − R, Lᵢ for B − R < a ≤ B + R and zero otherwise. Multiplying all grades by the common positive factor √(log(2)/2) supplies the variance log(2) for one bit. The rank test at zero does not depend on the factor.

Dimension means the expected dimension of the subspace divided by the ambient dimension. The relevant test in [Definition 4.1, (O7)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) uses a matrix with one row and three columns, all equal to 1, and a single block of paths. The statistic is the dimension of the sum of the three level-zero spaces. Replicate this block twice, with matching readings on each copy.

For the proposed extension take independent draws (B₁,R₁) and (B₂,R₂) and the space V ⊗ V. For each reading i choose a basis adapted to Lᵢ in each factor. Retain the basis tensors for which the sum of their two grades divided by √2 meets the threshold. This subspace is independent of complements, since replacing a lower vector by itself plus a higher vector adds only terms with greater grade.

## Why the pair tests agree

For two distinct readings use their lines as a common basis. A uniformly selected basis position sees the two grades

    B + εR,   B − εR,

where ε is a uniform independent sign. Since εR is an independent standard normal, the two grades are independent centered normals of variance two. After duplication choose a uniform basis tensor. The two grades are the normalized sums of two independent copies of this same pair. Their joint law is unchanged. Repeating a reading gives the same invariance along the diagonal.

For any two columns of any matrix over K and arbitrary thresholds, the rank on a common basis position is the rank of the submatrix of the columns that pass their thresholds. Averaging over the positions and the Gaussian base depends only on the joint law. Hence all one- and two-column tests agree. In particular for two distinct readings with both columns equal to 1 and both thresholds zero, the dimension of the sum is 1 − (1/2)² = 3/4 in both models.

## The third column

In one block, all level-zero spaces are simultaneously zero, their respective lines, or the full space. The first two already span the third in every case.

Write D = B₁ + B₂. In two blocks the thresholds are determined by the four numbers D ± R₁ ± R₂. Boundary equalities have probability zero. When no tensor survives, adding the third column cannot change the sum. If at least two survive, every level-zero space contains Lᵢ ⊗ V when R₁ > R₂ or V ⊗ Lᵢ when R₂ > R₁. Two readings then span the whole space.

Exactly one tensor survives per reading on the event

    −(R₁ + R₂) ≤ D < −|R₁ − R₂|.

There the three lines are Lᵢ ⊗ Lᵢ. Their three generators are independent because the third has a nonzero off-diagonal coordinate while the first two occupy separate diagonal coordinates. The extra column gains rank one out of four.

The three random variables D/√2, (G₁ + G₂)/√2 and (G₁ − G₂)/√2 are independent standard normals. The larger and smaller of the last two absolute values are (R₁ + R₂)/√2 and |R₁ − R₂|/√2. Thus the event asks that the first absolute value be the median and the first sign be negative. It has probability (1/3)(1/2) = 1/6. The normalized dimension rises by (1/4)(1/6) = **1/24**.

The discrepancy is invisible to all pair laws. This gives an exact falsification test for independent tensor duplication of this rank-two model.
