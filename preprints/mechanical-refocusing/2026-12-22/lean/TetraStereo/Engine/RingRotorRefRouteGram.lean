import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointFixed

/-!
# A two-moment test for the image of one vector

Two reflections identify any two pairs with the same real Gram
matrix. This transports the coordinate model from the weights to
the prescribed vectors, including collinear pairs.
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

variable {M : Set ℝ} {u v a c : X}

omit [FiniteDimensional ℝ X] in
theorem transport (ha : ‖a‖^2 = ‖u‖^2) (hc : ‖c‖^2 = ‖v‖^2)
    (he : ⟪a,c⟫_ℝ = ⟪u,v⟫_ℝ) :
    ∃ R : X ≃ₗᵢ[ℝ] X, R a = u ∧ R c = v := by
  let P := (Submodule.span ℝ {a-u})ᗮ.reflection
  let Q := (Submodule.span ℝ {P c-v})ᗮ.reflection
  have ea : P a = u := Submodule.reflection_sub ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ha)
  have ec : Q (P c) = v := Submodule.reflection_sub
    ((P.norm_map c).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hc))
  have fix : Q u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,← he,← ea,
      P.inner_map_map,sub_self]
  exact ⟨P.trans Q,(congrArg Q ea).trans fix,ec⟩

def moments (M : Set ℝ) (u v : X) : Prop :=
  (u = 0 ∧ v = 0) ∨
  (u ≠ 0 ∧ ∃ f w : Fin (Module.finrank ℝ X) → ℝ,
    (∀ i, f i ∈ M) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ⟪u,v⟫_ℝ / ‖u‖^2 = ∑ i, w i * f i ∧
    ‖v‖^2 / ‖u‖^2 = ∑ i, w i * f i ^ 2)

omit [FiniteDimensional ℝ X] in
theorem coordinates (B : OrthonormalBasis (Fin (Module.finrank ℝ X)) ℝ X)
    (f : Fin (Module.finrank ℝ X) → ℝ) (hf : ∀ i, f i ∈ M)
    (he : ∀ i, ⟪B i,v⟫_ℝ = f i * ⟪B i,u⟫_ℝ) : moments M u v := by
  rcases eq_or_ne u 0 with hu|hu
  · left
    refine ⟨hu,?_⟩
    rw [← B.sum_repr' v]
    simp [he,hu]
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine .inr ⟨hu,f,(fun i => ⟪B i,u⟫_ℝ^2 / ‖u‖^2),hf,fun i => by positivity,?_,?_,?_⟩
  · rw [← Finset.sum_div,B.sum_sq_inner_right,div_self hn]
  · rw [← B.sum_inner_mul_inner u v,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he,real_inner_comm (B i) u]
    ring
  · rw [← B.sum_sq_inner_right v,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he]
    ring

theorem realize (hm : moments M u v) (hu : u ≠ 0) :
    ∃ (B : OrthonormalBasis (Fin (Module.finrank ℝ X)) ℝ X)
      (f : Fin (Module.finrank ℝ X) → ℝ), (∀ i, f i ∈ M) ∧
        ∀ i, ⟪B i,v⟫_ℝ = f i * ⟪B i,u⟫_ℝ := by
  obtain ⟨_,f,w,hf,hw,hw',he,hv⟩ := hm.resolve_left (fun h => hu h.1)
  let B := stdOrthonormalBasis ℝ X
  let g := fun i => Real.sqrt (w i) * ‖u‖
  let a := ∑ i, g i • B i
  let c := ∑ i, (f i * g i) • B i
  have aa (i) : ⟪B i,a⟫_ℝ = g i := by
    simp [a,inner_sum,real_inner_smul_right,B.inner_eq_ite]
  have cc (i) : ⟪B i,c⟫_ℝ = f i * g i := by
    simp [c,inner_sum,real_inner_smul_right,B.inner_eq_ite]
  have gs (i) : g i ^ 2 = w i * ‖u‖^2 := by
    unfold g
    rw [mul_pow,Real.sq_sqrt (hw i)]
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hu' : ‖a‖^2 = ‖u‖^2 := by
    rw [← B.sum_sq_inner_right a]
    simp_rw [aa,gs,← Finset.sum_mul,hw',one_mul]
  have hv' : ‖c‖^2 = ‖v‖^2 := by
    rw [← B.sum_sq_inner_right c,(div_eq_iff hn).mp hv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cc,mul_pow,gs]
    ring
  have he' : ⟪a,c⟫_ℝ = ⟪u,v⟫_ℝ := by
    rw [← B.sum_inner_mul_inner a c,(div_eq_iff hn).mp he,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (B i) a,aa,cc,mul_left_comm,← sq,gs]
    ring
  obtain ⟨R,ra,rc⟩ := transport hu' hv' he'
  refine ⟨B.map R,f,hf,fun i => ?_⟩
  rw [B.map_apply,← rc,← ra,R.inner_map_map,R.inner_map_map,aa,cc]

assert_kernel_only transport
assert_kernel_only moments
assert_kernel_only coordinates
assert_kernel_only realize

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
