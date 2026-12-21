import TetraStereo.Combinatorics.ProductZero

/-! # Adding the same delay preserves distances across unrelated charts -/
namespace Graviterra.LossGrid
open GridMetric Radix CubeAdapt CubeChart FrameRoute Filter Topology Fintype
noncomputable section
variable {A : Type} {P Q : ℝ → Setoid A} (B : Code P) (C : Code Q) (r : ℝ)

def Code.delay : Code (affine P 1 r) where
  m := B.m
  d := B.d
  pos := B.pos
  e := B.e
  t i := B.t i + r
  anti := fun _ _ le => add_le_add_left (B.anti le) _
  reads := by
    intro t x y
    rw [affine,div_one,B.reads]
    simp only [sub_le_iff_le_add]

variable {S : SignedSelection.Rules} (h : SignedSelection.Output S) [Fintype A] [Nonempty A]
    (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

omit [Nonempty A] in
lemma Code.delay_scores (k : ℕ) :
    (B.delay r).scores c k = B.scores c k + fun _ => envelope c r k := by
  funext i
  exact add_div _ _ _

theorem Code.common_delay :
    sq (G) ((B.delay r).value c h u) ((C.delay r).value c h u) =
      sq (G) (B.value c h u) (C.value c h u) := by
  let F {R : ℝ → Setoid A} (X : Code R) := (X.package c u).sample h (fun _ => 1)
  have e (k) :
      sq (realized S) ((F (B.delay r)).atStage k) ((F (C.delay r)).atStage k) =
        sq (realized S) ((F B).atStage k) ((F C).atStage k) := by
    unfold F
    rw [Code.exact_stage,Code.exact_stage,Code.exact_stage,Code.exact_stage,
      delay_scores,delay_scores]
    exact chart_shift h (u k) (B.chart c k).symm (C.chart c k).symm _ _ _
  exact tendsto_nhds_unique_of_eventuallyEq
    ((Passage.universeOf h).distance (.read (F (B.delay r))) (.read (F (C.delay r))))
    ((Passage.universeOf h).distance (.read (F B)) (.read (F C)))
    (Eventually.of_forall e)

theorem common_delay (p : Path P) (q : Path Q) :
    sq (G) (reading h c u (affine_path p one_pos r))
      (reading h c u (affine_path q one_pos r)) =
      sq (G) (reading h c u p) (reading h c u q) := by
  obtain ⟨X⟩ := exists_code p
  obtain ⟨Z⟩ := exists_code q
  rw [via h c u _ (X.delay r),via h c u _ (Z.delay r),via h c u p X,via h c u q Z]
  exact X.common_delay Z r h c u

omit [Fintype A] [Nonempty A] in
theorem time_delay (p : Path P) (x y : A) (ne : x ≠ y) :
    ChainFactor.loss (affine P 1 r) x y = ChainFactor.loss P x y + r := by
  apply eq_of_forall_le_iff
  intro a
  rw [ChainFactor.loss,(affine_path p one_pos r).separation _ _ ne,← sub_le_iff_le_add,
    ChainFactor.loss,p.separation _ _ ne,affine,div_one]

#print axioms Code.delay
#print axioms Code.delay_scores
#print axioms Code.common_delay
#print axioms common_delay
#print axioms time_delay
end
end Graviterra.LossGrid
