import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteGrid

/-!
# Squared frequencies on the duration grid
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Endpoint Refocus
open scoped InnerProductSpace Topology

namespace SpringRange
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P S D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h t k j : ℝ} {x y z d : X} {E : Submodule ℝ X} {b : Bool}

open Real
variable {τ : ℝ}

theorem times_iff (g : grid L τ) (k : ℝ) :
    (∀ t ∈ L, Real.sin (k*t) = 0) ↔ Real.sin (k*τ) = 0 := by
  constructor
  · exact fun h => closed_zero h ((g τ).mpr ⟨1,by simp⟩)
  intro h t ht
  obtain ⟨i,hi⟩ := Real.sin_eq_zero_iff.mp h
  obtain ⟨n,rfl⟩ := (g t).mp (subset_closure (AddSubgroup.subset_closure ht))
  refine Real.sin_eq_zero_iff.mpr ⟨n*i,?_⟩
  rw [Int.cast_mul,mul_assoc,hi,mul_left_comm]

theorem fixed_iff (k t : ℝ) : Real.cos (k*t) = 1 ↔ Real.sin ((k/2)*t) = 0 := by
  rw [Real.cos_eq_one_iff,Real.sin_eq_zero_iff]
  apply exists_congr
  intro n
  constructor <;> intro h <;> linarith

theorem sign_iff (g : grid L τ) {m : ℤ} (he : (m : ℝ)*π = k*τ) :
    changesSign L k ↔ Odd m := by
  have hz := (times_iff g k).mpr (Real.sin_eq_zero_iff.mpr ⟨m,he⟩)
  have eq : ¬changesSign L k ↔ ∀ t ∈ L, Real.sin ((k/2)*t) = 0 := by
    constructor
    · intro no t ht
      exact (fixed_iff k t).mp ((Real.sin_eq_zero_iff_cos_eq.mp (hz t ht)).resolve_right
        fun e => no ⟨t,ht,e⟩)
    · rintro hs ⟨t,ht,e⟩
      linarith [(fixed_iff k t).mpr (hs t ht)]
  rw [← Int.not_even_iff_odd,← not_iff_not,not_not,eq,times_iff g,Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h : (m : ℝ) = ((n+n : ℤ) : ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      rw [Int.cast_add,he]
      linarith
    exact_mod_cast h
  · rintro ⟨n,rfl⟩
    rw [Int.cast_add] at he
    exact ⟨n,by linarith⟩

def lattice (τ : ℝ) (b : Bool) : Set ℝ :=
  {a | ∃ m : ℤ, 0 < m ∧ (Odd m ↔ b = true) ∧ a = ((m : ℝ)*π/τ)^2}

theorem spectrum_eq (g : grid L τ) (hp : 0 < τ) : spectrum L = lattice τ := by
  funext b
  ext a
  constructor
  · rintro ⟨k,hk,rfl,hs,sign⟩
    obtain ⟨m,he⟩ := Real.sin_eq_zero_iff.mp ((times_iff g k).mp hs)
    have hm : 0 < (m : ℝ) :=
      pos_of_mul_pos_left (he.symm ▸ mul_pos hk hp : 0 < (m : ℝ)*π) Real.pi_pos.le
    refine ⟨m,by exact_mod_cast hm,(sign_iff g he).symm.trans sign,?_⟩
    rw [he,mul_div_cancel_right₀ _ hp.ne']
  · rintro ⟨m,hm,hs,rfl⟩
    have eq : (m : ℝ)*π = ((m : ℝ)*π/τ)*τ := (div_mul_cancel₀ _ hp.ne').symm
    refine ⟨_,by positivity,rfl,(times_iff g _).mpr (Real.sin_eq_zero_iff.mpr ⟨m,eq⟩),
      (sign_iff g eq).trans hs⟩

assert_kernel_only times_iff
assert_kernel_only fixed_iff
assert_kernel_only sign_iff
assert_kernel_only lattice
assert_kernel_only spectrum_eq

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
