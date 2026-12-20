# Why every finite search has a survivor

This is the external dependency in [the construction](Construction.md). We give the source chain and a reduction to a weaker input before the replication theorem. The external Lean files were inspected at commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`. They were not built here. The kernel logs in this package apply only to the local modules.

## 1. Exactly what we need

Use a mass-one rational rank geometry with the two signed bit orbits of [Section 1](Construction.md#1-what-we-read-from-the-table), rank-preserving relabeling, and exact disjoint matrix independence. Assume only the following score facts.

* A bit and its opposite have two-flag law $(X,-X)$ with mean zero and variance one for $X$. No density assumption.
* On three bits the two signed totals are fixed by the flip of the third bit controlled by the first two.

We need neither replication nor a Gaussian law on this input. The [released binary existence theorem](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean#L8-L10) supplies the starting object for the following chain in project 13. Follow [lines 64–66](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/SurjectiveIffValuation.lean#L64-L66) through [mixed seeds](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/NonemptyMixedAlphabetSeedOfBinary.lean#L16-L18) and [representation](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/NonemptyRepresentedGaussianModelOfSeed.lean#L15-L18). Stop at [RepresentedGaussianModel](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/RepresentedGaussianModel.lean#L15-L27). Use only its binary coordinates.

The fields `prod` and `add` give box multiplication and disjoint addition. The representation, model and generation fields give the [action](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/SubEqApp.lean#L167-L171). The moment identities used in [DoubleModel](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/DoubleModel.lean#L44-L55) and the norm and common-chain distance identities used in [MassRep](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/MassRep.lean#L22-L28) apply to the represented model. In that argument normality is required to convert the covariance into joint tails. Neither the moments nor the common-chain distance depend on it.

Take loss times $1,-1$ on the same bit, rescaling scores by $1/\sqrt{\log 2}$. The two means vanish, the squared norms are one and the squared distance is four. Thus the joint integral of $(X+Y)^2$ vanishes, giving the opposite law. In either sign the sum on three independent coordinates is the path dropping the full cube at that signed time. Its invariance follows from equivariance. This verifies the stated inputs. Alternatively the [power-invariant result](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/MassRep.lean#L46-L60) with its inherited product law directly satisfies all the tests, by the column elimination argument in [Extension](../threshold/Extension.md#5-preservation-and-uniqueness).

This dependency is substantial. In particular, no claim is made that abstract finite feasibility follows just from constructing a single three-bit geometry.

## 2. Produce consistency from the weaker input

Adapt the [harmonic weights](../seven-closure/REPLICATION.md) to the represented system. On $m$ disjoint copies of the binary universe replace each primitive flag by its weighted sum with
$$
 H_m=\sum_{s=1}^m 1/s,\qquad w_s=1/\sqrt{sH_m}.
$$
Use the same placements for every label. The diagonal action gives exact equivariance. Every disjoint box equation holds at each stage by independence on the enlarged disjoint blocks, first for finite expressions and then for grid limits. The independent grid argument works for atoms too, with inclusive cuts obtained from outer thresholds by monotone limits. Opposite scores remain opposite. Both three-bit sums are fixed under the diagonal gate because we may group the $3m$ independent coordinates by copy and apply the starting identity in each copy.

The squared weights sum to one and the maximum tends to zero. The weighted sums converge in law to a standard normal by the triangular array central limit theorem. Indeed the Lindeberg sum at $\epsilon$ is bounded by $\mathbb E[X^2\,1_{\{|X|>\epsilon/\max w_s\}}]$. Within an independent coordinate family the joint sums converge to independent normals. The three-bit median intersection therefore tends to $1/2$ for each sign.

For a fixed replication test reorder the copies of each whole source block together, including all its occurrences in all terms. On a common $qm$-slot chart the original coefficients are $w$ padded by zero and the copied coefficients are
$$
             (D_qw)_s=q^{-1/2}w_{\lceil s/q\rceil}.
$$
This uses one relabeling of the finite cube, extended on spectators. On the first $m$ slots $(D_qw)_s\le w_s$. Both vectors have norm one. Consequently
$$
 \|w-D_qw\|_2^2
 \le 2\sum_{s>m}(D_qw)_s^2
 \le 2(H_m-H_{\lfloor m/q\rfloor})/H_m \longrightarrow 0
$$
for fixed $q$, taking $H_0=0$. The difference is the squared flag distance in this comparison chart. Thus cut discrepancies tend to zero by the small-interval estimate in [Alphabets](Alphabets.md#2-compare-codes-at-every-threshold) and convergence to an atomless marginal. All finite operation errors add.

To check the actual **finite** tests, hold the mesh parameter fixed while $m$ grows. For a grid on $q$ independent readings, the missed rank is bounded by the probability of an out-of-range reading plus the probability that the normalized sum lies within one rounding width above threshold. In the limit the latter is at most the width by normality. The same reasoning applies to the three-bit grids. Thus every subsequential limit of the table entries satisfies the prescribed finite grid bounds. By successive subsequence extraction over countably many terms and a diagonal sequence we get one exact feasible table. This argument only certifies that boxes survive. [Selection](Selection.md) chooses the resulting model without using that subsequence or reading any ranks from the external model.
