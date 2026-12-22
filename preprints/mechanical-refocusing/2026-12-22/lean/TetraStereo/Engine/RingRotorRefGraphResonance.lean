import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphSlice

/-! # A single nonzero time sees at most one squared frequency -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ι → E} {k : ι → ℝ} {x y : X} {a b : ℝ}

namespace Generic
open MeasureTheory

def ratios : Set ℝ := Set.range fun q : ℤ × ℤ => ((q.1 : ℝ)/q.2)^2

theorem ratio_mem (ha : 0 < a) (hn : h ≠ 0)
    (sa : Real.sin (a*h) = 0) (sb : Real.sin (b*h) = 0) :
    b^2 / a^2 ∈ ratios := by
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp sa
  obtain ⟨n,hn'⟩ := Real.sin_eq_zero_iff.mp sb
  have hnz : (m : ℝ) ≠ 0 := left_ne_zero_of_mul (hm.symm ▸ mul_ne_zero ha.ne' hn)
  have e : (n : ℝ)/m = b/a := by
    apply (div_eq_div_iff hnz ha.ne').mpr
    apply mul_right_cancel₀ hn
    calc
      _ = (n : ℝ)*(a*h) := mul_assoc _ _ _
      _ = (b*h)*m := by rw [← hm,← hn']; ring
      _ = _ := by ring
  exact ⟨(n,m),by change ((n:ℝ)/m)^2 = _; rw [e,div_pow]⟩

namespace Slices
variable (S : Slices d J)

theorem witness (u : Resonance (linearBonds J k) T L x a) :
    ∃ z, S.proj z x ≠ 0 := by
  by_contra! no
  have e := S.detect (pow_ne_zero _ u.positive.ne') u.mode no
  have h := u.unit
  simp [e] at h

include S in
theorem equal (hs : Separated d k ratios) (hl : h ∈ L) (hn : h ≠ 0)
    (u : Resonance (linearBonds J k) T L x a)
    (w : Resonance (linearBonds J k) T L y b) : b^2 = a^2 := by
  obtain ⟨z,hz⟩ := S.witness u
  obtain ⟨t,ht⟩ := S.witness w
  haveI ha : a^2 ≠ 0 := pow_ne_zero _ u.positive.ne'
  have hb : b^2 ≠ 0 := pow_ne_zero _ w.positive.ne'
  by_contra ne
  have r := ratio_mem u.positive hn (u.times h hl) (w.times h hl)
  apply hs _ r (div_ne_zero hb ha) (mt (div_eq_one_iff_eq ha).mp ne) _ ha _ _ hz ht (S.mode u.mode z)
  rw [div_mul_cancel₀ _ ha]
  exact S.mode w.mode t

include S in
theorem single (hs : Separated d k ratios) (hl : h ∈ L) (hn : h ≠ 0)
    (T : X →L[ℝ] X) : ∃ a : ℝ, 0 < a ∧
      ∀ x ∈ quiet (linearBonds J k) T L, linearBonds J k x = (-a) • x := by
  rw [quiet_eq_span (linearBonds_symm _ _) hl hn]
  obtain ⟨a,ha,e⟩ : ∃ a : ℝ, 0 < a ∧
      ∀ y b, Resonance (linearBonds J k) T L y b → b^2 = a := by
    by_cases hu : ∃ x a, Resonance (linearBonds J k) T L x a
    · obtain ⟨x,a,u⟩ := hu
      exact ⟨a^2,pow_pos u.positive _,fun _ _ w => S.equal hs hl hn u w⟩
    exact ⟨1,one_pos,fun y b w => (hu ⟨y,b,w⟩).elim⟩
  let A : Module.End ℝ X := (linearBonds J k).toLinearMap
  refine ⟨a,ha,?_⟩
  have sub : Submodule.span ℝ {x | ∃ b, Resonance (linearBonds J k) T L x b} ≤
      A.eigenspace (-a) := by
    apply Submodule.span_le.mpr
    rintro y ⟨b,w⟩
    exact Module.End.mem_eigenspace_iff.mpr (by rw [← e y b w]; exact w.mode)
  exact fun _ hx => Module.End.mem_eigenspace_iff.mp (sub hx)

assert_kernel_only ratios
assert_kernel_only ratio_mem
assert_kernel_only witness
assert_kernel_only equal
assert_kernel_only single
end Slices
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
