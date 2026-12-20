import TetraStereo.Combinatorics.GridPathComplete
import TetraStereo.Combinatorics.GridPathMarginal
import TetraStereo.Combinatorics.GridPathGaussian

/-! # Every pair in the metric closure of the generated readings is Gaussian

The completion is taken in the actual flag distance of the selected
table. The two approximating sequences can use unrelated supports,
different groupings of the sums, and varying variances.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory ProbabilityTheory Replication RankForcing.Table SignedSelection
open scoped Topology NNReal
noncomputable section

variable {S : Rules} {X Y : ℕ → Flag (termRank S)} {A B : Flag (termRank S)}
local notation "G" => realized S

theorem gaussianMetricLimit {v w : ℝ≥0} (a : Normal A v) (b : Normal B w)
    (c : Tendsto (fun i => sq (G) (X i) A) atTop (𝓝 0))
    (d : Tendsto (fun i => sq (G) (Y i) B) atTop (𝓝 0))
    (x : ∀ i, average (X i) = 0) (y : ∀ i, average (Y i) = 0)
    (pair : ∀ i, IsGaussian (law (G) (X i) (Y i))) :
    IsGaussian (law (G) A B) := by
  by_cases hv : v = 0
  · exact zeroPair a b (.inl hv)
  by_cases hw : w = 0
  · exact zeroPair a b (.inr hw)
  obtain ⟨u,m⟩ := a.cuts_of_metric hv c
  obtain ⟨z,n⟩ := b.cuts_of_metric hw d
  exact u.gaussian z m n x y pair

def generatedHull (h : Output S) : Set (Flag (termRank S)) :=
  letI := metric (realized S)
  closure {A | Generated h A}

variable {h : Output S}

theorem Generated.mem_hull (x : Generated h A) : A ∈ generatedHull h := by
  letI := metric (realized S)
  exact subset_closure (s := {A | Generated h A}) x

private theorem normalSetComplete (S : Rules) :
    letI := metric (realized S)
    IsComplete {A : Flag (termRank S) | ∃ v : ℝ≥0, Normal A v} := by
  letI := metric (realized S)
  exact completeSpace_coe_iff_isComplete.mp (normalComplete S)

theorem hullNormal (x : A ∈ generatedHull h) : ∃ v : ℝ≥0, Normal A v := by
  letI := metric (realized S)
  have sub : {A | Generated h A} ⊆ {A : Flag (termRank S) | ∃ v : ℝ≥0, Normal A v} :=
    fun _ a => ⟨_, Generated.normal a⟩
  exact closure_minimal sub (normalSetComplete S).isClosed x

theorem hullComplete (h : Output S) :
    letI := metric (realized S)
    CompleteSpace (generatedHull h) := by
  letI := metric (realized S)
  apply completeSpace_coe_iff_isComplete.mpr
  intro f cf fs
  obtain ⟨x,_,hx⟩ := normalSetComplete S f cf (fs.trans (principal_mono.mpr fun _ a => hullNormal a))
  exact ⟨x,isClosed_iff_clusterPt.mp isClosed_closure x (cf.left.mono (le_inf hx fs)),hx⟩

theorem hullApprox : A ∈ generatedHull h ↔ ∃ X : ℕ → Flag (termRank S),
    (∀ i, Generated h (X i)) ∧ Tendsto (fun i => sq (G) (X i) A) atTop (𝓝 0) := by
  letI := metric (realized S)
  rw [generatedHull,mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨X,x,c⟩
    refine ⟨X,x,?_⟩
    have e := (tendsto_iff_dist_tendsto_zero.mp c).pow 2
    change Tendsto (fun i => Real.sqrt (sq (G) (X i) A) ^ 2) atTop (𝓝 ((0:ℝ) ^ 2)) at e
    simpa only [Real.sq_sqrt (cost_nonneg _ _ _),zero_pow (by decide : 2 ≠ 0)] using e
  rintro ⟨X,x,c⟩
  refine ⟨X,x,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simpa only [Real.sqrt_zero] using c.sqrt

theorem generatedMetricLimit (c : Tendsto (fun i => sq (G) (X i) A) atTop (𝓝 0))
    (d : Tendsto (fun i => sq (G) (Y i) B) atTop (𝓝 0))
    (x : ∀ i, Generated h (X i)) (y : ∀ i, Generated h (Y i)) :
    IsGaussian (law (G) A B) := by
  obtain ⟨_,a⟩ := hullNormal (h := h) (hullApprox.mpr ⟨X,x,c⟩)
  obtain ⟨_,b⟩ := hullNormal (h := h) (hullApprox.mpr ⟨Y,y,d⟩)
  exact gaussianMetricLimit a b c d (fun i => generatedCenter (x i))
    (fun i => generatedCenter (y i)) (fun i => generatedGaussian (x i) (y i))

theorem hullGaussian (x : A ∈ generatedHull h) (y : B ∈ generatedHull h) :
    IsGaussian (law (G) A B) := by
  obtain ⟨X,u,c⟩ := hullApprox.mp x
  obtain ⟨Y,v,d⟩ := hullApprox.mp y
  exact generatedMetricLimit c d u v

#print axioms gaussianMetricLimit
#print axioms Generated.mem_hull
#print axioms hullNormal
#print axioms hullComplete
#print axioms hullApprox
#print axioms generatedMetricLimit
#print axioms hullGaussian
end
end Graviterra.GridMetric
