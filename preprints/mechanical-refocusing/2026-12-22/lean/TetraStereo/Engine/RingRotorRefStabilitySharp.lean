import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityTransfer

/-! # Optimal stability exponents for physical mixtures with a common background -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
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

/-- At the highest index the discrepancy is the attained maximum over
exactly the retained rows. At all smaller indices every modal reading agrees.
Take d = 2r-2 for two caps and d = 2r-1 for a reference cap. -/
def Sharpness (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (q : Q → Row P)
    (R h : ℝ) (i : ι) (d : ℕ) : Prop :=
  ∀ C θ δ : ℝ, 0 < δ → 1/((d:ℝ)+1) < θ →
    ∃ (a b : System P J R) (ε : ℝ), a.base = P ∧ b.base = P ∧ a.Bounded 1 ∧ b.Bounded 1 ∧
      (a.atoms i).mass = 1 ∧ (b.atoms i).mass = 1 ∧
      (a.nodes i).card ≤ (d+2)/2 ∧ (b.nodes i).card ≤ (d+3)/2 ∧
      (∀ j, j ≠ i → a.nodes j = ∅ ∧ b.nodes j = ∅) ∧
      (∀ r : Row P, ∀ j < d+1, b.report r h j = a.report r h j) ∧
      0 < ε ∧ ε < δ ∧
      (∀ t, |b.report (q t) h (d+1) - a.report (q t) h (d+1)| ≤ ε) ∧
      (∃ t, |b.report (q t) h (d+1) - a.report (q t) h (d+1)| = ε) ∧
      C * ε^θ < Wpow (a.atoms i) (b.atoms i) 1

theorem sharp (hp : P.toLinearMap.IsSymmetric) (ht : 0 < h) (hR : 0 < R) (i : ι)
    (vis : ∃ t, 0 < (q t).weight J (d+1) i) : Sharpness P J q R h i d := by
  intro C θ δ hδ hθ
  obtain ⟨t,v⟩ := vis
  let gain := fun k => |(q k).matrix J h (d+1) i|
  obtain ⟨k,_,great⟩ := Finset.exists_max_image Finset.univ gain ⟨t,Finset.mem_univ t⟩
  have hg : 0 < gain k :=
    (abs_pos.mpr (mul_ne_zero ((q t).nonzero ht (d+1)) v.ne')).trans_le
      (great t (Finset.mem_univ _))
  obtain ⟨u,v,hu,hv,cu,cv,box,lo,top,small,bad⟩ :=
    no_better (R/2) R (C * (gain k)^θ) θ (δ / gain k) d
      (by positivity) (by linarith) (by positivity) hθ
  obtain ⟨a,w⟩ := witness hp J i u (fun x hx =>
    (half_pos hR).trans_le (box x (Finset.mem_union_left _ hx)))
  obtain ⟨b,z⟩ := witness hp J i v (fun x hx =>
    (half_pos hR).trans_le (box x (Finset.mem_union_right _ hx)))
  refine ⟨a,b,gain k * gap u v (d+1),w.base,z.base,w.bounded hu,z.bounded hv,
    (w.val _).trans hu,(z.val _).trans hv,by rw [w.nodes]; exact cu,
    by rw [z.nodes]; exact cv,fun j hj => ⟨w.rest j hj,z.rest j hj⟩,
    w.transfer z ht lo,mul_pos hg top,?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hg).mp small
  · intro l
    rw [w.signal_gap z ht lo,abs_mul,abs_of_pos top]
    exact mul_le_mul_of_nonneg_right (great l (Finset.mem_univ _)) top.le
  · exact ⟨k,by rw [w.signal_gap z ht lo,abs_mul,abs_of_pos top]⟩
  · rw [cost_congr (a := a.atoms i) (b := b.atoms i) w.nodes z.nodes w.val z.val,
      Real.mul_rpow hg.le top.le,← mul_assoc]
    exact bad

theorem sharp_full (hp : P.toLinearMap.IsSymmetric) (ht : 0 < h) (hR : 0 < R)
    (f : FullRank q J (d+2)) (i : ι) : Sharpness P J q R h i d := by
  obtain ⟨t,hx,hz⟩ := f.sees i
  exact sharp hp ht hR i ⟨t,(q t).strict _ _ hx hz⟩

theorem sharp_diagonal (hp : P.toLinearMap.IsSymmetric) (ht : 0 < h) (hR : 0 < R)
    (f : FullRank q J (d+1)) (i : ι) :
    Sharpness P J (fun t => (q t).diag) R h i d := by
  obtain ⟨t,hx,_⟩ := f.sees i
  exact sharp hp ht hR i ⟨t,(q t).diag.strict _ _ hx hx⟩

assert_kernel_only sharp
assert_kernel_only sharp_full
assert_kernel_only sharp_diagonal
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
