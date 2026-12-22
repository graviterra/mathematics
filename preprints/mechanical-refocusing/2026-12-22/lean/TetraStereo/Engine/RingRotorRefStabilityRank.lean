import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilitySystem

/-! # The modal rank assumption gives uniform left inverses for the actual readings -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 270000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

def FullRank (q : Q → Row P) (J : ι → X →L[ℝ] Y) (n : ℕ) : Prop :=
  ∀ j < n, ∀ u : ι → ℝ, (∀ t, ∑ i, (q t).weight J j i * u i = 0) → u = 0

theorem inverse_exists (A : Q → ι → ℝ)
    (ha : ∀ u : ι → ℝ, (∀ t, ∑ i, A t i * u i = 0) → u = 0) :
    ∃ C : ι → Q → ℝ, ∀ u : ι → ℝ, ∀ i, ∑ t, C i t * (∑ e, A t e * u e) = u i := by
  classical
  let M := Matrix.of A
  have inj : LinearMap.ker M.toLin' = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    exact fun u hu => ha u (fun t => congrFun hu t)
  obtain ⟨f,hf⟩ := M.toLin'.exists_leftInverse_of_injective inj
  refine ⟨LinearMap.toMatrix' f,fun u i => ?_⟩
  have e : (LinearMap.toMatrix' f).mulVec (M.toLin' u) = u := by
    rw [LinearMap.toMatrix'_mulVec,← LinearMap.comp_apply,hf,LinearMap.id_apply]
  exact congrFun e i

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem FullRank.inverse (f : FullRank q J n) (ht : 0 < h) :
    ∃ (C : ℕ → ι → Q → ℝ) (L : ℝ), 0 ≤ L ∧
      (∀ j < n, ∀ u : ι → ℝ, ∀ i, ∑ t, C j i t * (∑ e, (q t).matrix J h j e * u e) = u i) ∧
      (∀ j < n, ∀ i, ∑ t, |C j i t| ≤ L) := by
  have each (j : Fin n) := inverse_exists (fun t => (q t).matrix J h j.val)
    (fun u hu => f j.val j.isLt u fun t =>
      (mul_eq_zero.mp (show (q t).scale h j.val * (∑ i, (q t).weight J j.val i * u i) = 0 from
        by simpa only [Row.matrix,mul_assoc,Finset.mul_sum] using hu t)).resolve_left
          ((q t).nonzero ht j.val))
  choose c hc using each
  let C (j : ℕ) := if hj : j < n then c ⟨j,hj⟩ else 0
  obtain ⟨L,hL⟩ := (finite_range (fun p : Fin n × ι => ∑ t, |C p.1.val p.2 t|)).bddAbove
  refine ⟨C,max 0 L,le_max_left _ _,fun j hj u i => ?_,fun j hj i =>
    le_trans (hL (mem_range_self ((⟨j,hj⟩ : Fin n),i))) (le_max_right _ _)⟩
  simp only [C,dif_pos hj]
  exact hc ⟨j,hj⟩ u i

assert_kernel_only inverse_exists
assert_kernel_only FullRank.inverse
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
