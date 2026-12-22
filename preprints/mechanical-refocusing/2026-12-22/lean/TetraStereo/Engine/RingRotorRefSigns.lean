import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSilent
import TetraStereo.Engine.RingRotorRefModeSign

/-!
# The squared projection of every resonant mode is visible at all pooled times
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}


omit [FiniteDimensional ℝ X] in
theorem Axis.signs (r : Axis F d k) (hs : ∀ t ∈ L, Real.sin (k*t) = 0)
    (e : Edge (limit (travel F L)) x y) :
    ⟪d,y⟫_ℝ = ⟪d,x⟫_ℝ ∨ ⟪d,y⟫_ℝ = -⟪d,x⟫_ℝ := by
  have he : closure (possible (travel F L)) ⊆
      {z : Ticket X | ⟪d,z.2.1⟫_ℝ ^ 2 = ⟪d,z.1⟫_ℝ ^ 2} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro ⟨x,y,b⟩ ⟨_,⟨q,v,t,m,ht,hx,hy,_⟩,_⟩
    change ⟪d,y⟫_ℝ ^ 2 = ⟪d,x⟫_ℝ ^ 2
    change q 0 = x at hx
    change q t = y at hy
    rw [← hy,← hx,r.reads (hs t ht) _ _ m,mul_pow]
    have hcos := Real.sin_sq_add_cos_sq (k*t)
    simp only [hs t ht,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at hcos
    rw [hcos,one_mul]
  obtain ⟨b,hb⟩ := e
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (@he (x,y,b) hb)

omit [FiniteDimensional ℝ X] in
theorem Axis.zero_at_rest (r : Axis F d k) (hx : F x = 0) : ⟪d,x⟫_ℝ = 0 := by
  have he := r.project x
  rw [hx,inner_zero_right] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ r.positive.ne'))

omit [FiniteDimensional ℝ X] in
theorem still (hc : Complete F) (hf : ContDiff ℝ 1 F) (hx : F x = 0) (h : ℝ) :
    hc.atTime h (x,0) = (x,0) := by
  have hm : Motion F (fun _ => x) (fun _ => 0) :=
    ⟨fun t => hasDerivAt_const t x,fun t => by rw [hx]; exact hasDerivAt_const t _⟩
  exact hc.actual hf hm h

assert_kernel_only Axis.signs
assert_kernel_only Axis.zero_at_rest
assert_kernel_only still

end TetraStereo.Engine.RingSaddle.Passage
end
