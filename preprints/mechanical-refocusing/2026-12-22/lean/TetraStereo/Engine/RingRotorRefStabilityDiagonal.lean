import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityOne

/-! # A positive final diagonal is guaranteed by the first modal rank test -/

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

def Row.diag (r : Row P) : Row P :=
  ⟨r.x,r.x,r.l,r.l,r.ex,r.ex,r.R,r.B,r.R,r.B,r.b,r.R0,r.B0,r.b,r.R0,r.B0⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem FullRank.sees (f : FullRank q J (d+1)) (i : ι) :
    ∃ t, J i (q t).x ≠ 0 ∧ J i (q t).z ≠ 0 := by
  classical
  by_contra! none
  let u : ι → ℝ := Pi.single i 1
  have h := f 0 (Nat.succ_pos _) u (by
    intro t
    by_cases hx : J i (q t).x = 0
    · simp [u,Pi.single_apply,Row.weight,entry,hx]
    · simp [u,Pi.single_apply,Row.weight,entry,none t hx])
  have : (1:ℝ) = 0 := by simpa [u] using congrFun h i
  exact one_ne_zero this

theorem one_cap_diagonal (f : FullRank q J (d+1)) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hm : 0 < m) (i : ι) :
    ∃ C : ℝ, ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed q a b h (d+1) ε →
      (∀ t, |b.report (q t).diag h (d+1) - a.report (q t).diag h (d+1)| ≤ ε) →
      ∀ ha : 0 < (a.atoms i).mass, ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (∀ j, 2*(a.nodes j).card ≤ d+1) →
      Wpow ((a.atoms i).unit ha) ((b.atoms i).unit hb) (d+1) ≤ C * ε := by
  obtain ⟨t,hx,_⟩ := f.sees i
  have hi : 0 < (q t).diag.weight J (d+1) i := (q t).diag.strict _ _ hx hx
  obtain ⟨C,hC⟩ := one_cap f ht hR hB hm i _ hi
  exact ⟨C,fun a b ha hb ε he obs top => hC a b ha hb ε he obs (top t)⟩

assert_kernel_only FullRank.sees
assert_kernel_only one_cap_diagonal
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
