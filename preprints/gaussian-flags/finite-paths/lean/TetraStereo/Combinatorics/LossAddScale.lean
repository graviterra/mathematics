import TetraStereo.Combinatorics.LossAdd

/-! # Nonnegative dilation, including complete collapse to the origin

Every signed time is rescaled before forming the grid. Zero is allowed,
so this also treats a path with every loss concentrated at zero.
-/
namespace Graviterra.LossGrid.Code
open Radix FrameRoute Fintype GridMetric SignedSelection Filter Topology
  RankForcing RankForcing.Table Replication ChainFactor
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] {P : ℝ → Setoid A}
  {S : Rules} (c : Clock) (h : Output S) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

variable (X : Code P) (a : ℝ≥0)

def rescaled : Code (model X.e ((a:ℝ) • X.t)) :=
  ⟨X.m,X.d,X.pos,(a:ℝ) • X.t,
    fun _ _ l => mul_le_mul_of_nonneg_left (X.anti l) a.coe_nonneg,
    X.e,model_reads _ _⟩

omit [Fintype A] [Nonempty A] in
theorem rescaled_loss (x y : A) (ne : x ≠ y) :
    loss (model X.e ((a:ℝ) • X.t)) x y = a * loss P x y := by
  obtain ⟨i,p,v⟩ := first_diff ne X.e
  rw [X.reads.first_time X.anti i p v]
  exact (X.rescaled a).reads.first_time (X.rescaled a).anti i p v

theorem value_rescaled :
    (X.rescaled a).value c h u = scale (G) a (X.value c h u) := by
  let b := (X.package c u).sample h (fun _ => 1)
  let z := ((X.rescaled a).package c u).sample h (fun _ => 1)
  apply ((Passage.universeOf h).identity (.read z) (.scaleBy a (.read b))).mpr
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun k => ?_
  change 0 = sq (realized S) (z.atStage k) (scale (realized S) a (b.atStage k))
  unfold z b
  have chart : (X.rescaled a).chart c k = X.chart c k := rfl
  have scores : (X.rescaled a).scores c k = (a:ℝ) • X.scores c k := by
    funext i
    exact mul_div_assoc _ _ _
  rw [(X.rescaled a).exact_stage,X.exact_stage,chart,scores]
  have eq : schedule h (u k) (X.chart c k).symm ((a:ℝ) • X.scores c k) =
      scale (realized S) a (schedule h (u k) (X.chart c k).symm (X.scores c k)) := by
    unfold schedule mixed relabel
    rw [(standardFlat h (u k)).smul _ a.coe_nonneg]
    exact (rigid (R := S) ⟨SignedOrbit.rename (lifted (u k) (X.chart c k).symm),h.action _⟩).scale
      _ a.coe_nonneg _
  rw [eq,sq_same]

#print axioms rescaled
#print axioms rescaled_loss
#print axioms value_rescaled
end
end Graviterra.LossGrid.Code
