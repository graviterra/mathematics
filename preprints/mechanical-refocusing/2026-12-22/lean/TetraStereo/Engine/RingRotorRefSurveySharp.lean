import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSurveyFinite
import TetraStereo.Engine.RingRotorRefLowerMotion
import TetraStereo.Engine.RingRotorRefClockProjection

/-! # A missed axis defeats every start in its orthogonal hyperplane -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.VariableTime

open Set Filter Endpoint Refocus Refocus.Isolation Census Real
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ} {B : Set X}
  {h : ℝ} {x y : X}

namespace AxisTest

variable {n : ℕ} (E : OrthonormalBasis (Fin n) ℝ X)
  {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) (hs : ∀ i, sin (k i * π) = 0)

omit [FiniteDimensional ℝ X] in
include hk hs in
theorem all_return : resonantSpace (force E k) 0 {π} = ⊤ := by
  apply top_unique
  intro z _
  have axis (i : Fin n) : Resonance (force E k) 0 {π} (E i) (k i) := by
    refine ⟨E.inner_eq_one i,rfl,hk i,?_,by rintro t (rfl : t = π); exact hs _⟩
    have eq (j : Fin n) : ⟪E j,force E k (E i)⟫_ℝ = ⟪E j,(-(k i ^ 2)) • E i⟫_ℝ := by
      rw [project,real_inner_smul_right]
      by_cases h : j = i
      · rw [h]
      rw [E.inner_eq_zero h,mul_zero,mul_zero]
    exact (E.sum_repr' _).symm.trans ((Finset.sum_congr rfl
      (fun j _ => congrArg (fun a : ℝ => a • E j) (eq j))).trans (E.sum_repr' _))
  rw [← E.sum_repr' z]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,axis i⟩)

include hk hs in
theorem trivial_record : record (limit (travel (force E k) {π})) = {(0,0)} := by
  ext ⟨x,c⟩
  rw [origin (harmonic_split E k) (analytic E k) (mem_singleton π) pi_ne_zero,all_return E hk hs]
  simp only [Submodule.top_orthogonal_eq_bot,Submodule.mem_bot,mem_singleton_iff,Prod.mk.injEq]
  exact and_congr_right fun hx => by rw [hx,sub_self]

include hk hs in
theorem destination (x y : X) :
    (x,y,0) ∈ observation (force E k) {π} ↔
      ∀ i, ⟪E i,y⟫_ℝ = ⟪E i,x⟫_ℝ * cos (k i * π) := by
  have sub (i : Fin n) : observation (force E k) {π} ⊆
      {p : Ticket X | ⟪E i,p.2.1⟫_ℝ = ⟪E i,p.1⟫_ℝ * cos (k i * π)} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro ⟨a,b,c⟩ ⟨_,⟨q,v,t,m,(rfl : t = π),rfl,rfl,rfl⟩,_⟩
    change ⟪E i,q π⟫_ℝ = ⟪E i,q 0⟫_ℝ * cos (k i * π)
    rw [coordinate m i (hk i).ne',Spring.position,hs,mul_zero,add_zero]
  refine ⟨fun h i => sub i h,fun h => ?_⟩
  let hc := (harmonic_split E k).complete
  let w := (hc.atTime π (x,0)).1
  have hw : (x,w,0) ∈ observation (force E k) {π} := Clock.rest_report hc (mem_singleton π) x
  have eq (i : Fin n) : ⟪E i,y⟫_ℝ = ⟪E i,w⟫_ℝ := (h i).trans (Eq.symm (sub i hw))
  have e : y = w := (E.sum_repr' _).symm.trans ((Finset.sum_congr rfl
    (fun j _ => congrArg (fun a : ℝ => a • E j) (eq j))).trans (E.sum_repr' _))
  rwa [e]

/-- The two frequency assignments agree at every start perpendicular to
the specified axis, including all destinations in the closed zero section. -/
theorem missed_axis (i : Fin n) :
    ∃ F G : X →L[ℝ] X, Split F (quadratic F) F 0 ∧ Split G (quadratic G) G 0 ∧
      AnalyticOnNhd ℝ F univ ∧ AnalyticOnNhd ℝ G univ ∧
      resonantSpace F 0 {π} = ⊤ ∧ resonantSpace G 0 {π} = ⊤ ∧
      record (limit (travel F {π})) = record (limit (travel G {π})) ∧
      (∀ x : X, ⟪E i,x⟫_ℝ = 0 → ∀ y : X,
        (x,y,0) ∈ observation F {π} ↔ (x,y,0) ∈ observation G {π}) ∧
      observation F {π} ≠ observation G {π} := by
  let a : Fin n → ℝ := fun _ => 2
  let b : Fin n → ℝ := fun j => if j = i then 1 else 2
  have ha (j) : 0 < a j := by norm_num [a]
  have hb (j) : 0 < b j := by unfold b; split <;> norm_num
  have sa (j) : sin (a j * π) = 0 := Real.sin_two_pi
  have sb (j) : sin (b j * π) = 0 := by
    unfold b; split
    · rw [one_mul,Real.sin_pi]
    exact Real.sin_two_pi
  refine ⟨force E a,force E b,harmonic_split E a,harmonic_split E b,analytic E a,analytic E b,
    all_return E ha sa,all_return E hb sb,(trivial_record E ha sa).trans
      (trivial_record E hb sb).symm,?_,?_⟩
  · intro x hx y
    rw [destination E ha sa,destination E hb sb]
    apply forall_congr'
    intro j
    by_cases h : j = i
    · simp [h,hx]
    simp [a,b,h]
  intro eq
  have hit : (E i,E i,0) ∈ observation (force E a) {π} := by
    rw [destination E ha sa]
    simp [a,Real.cos_two_pi]
  rw [eq,destination E hb sb] at hit
  have bad := hit i
  norm_num [b,E.inner_eq_one,Real.cos_pi] at bad

theorem nonspanning (hB : Submodule.span ℝ B ≠ ⊤) :
    ∃ F G : X →L[ℝ] X, Split F (quadratic F) F 0 ∧ Split G (quadratic G) G 0 ∧
      AnalyticOnNhd ℝ F univ ∧ AnalyticOnNhd ℝ G univ ∧
      resonantSpace F 0 {π} = ⊤ ∧ resonantSpace G 0 {π} = ⊤ ∧
      record (limit (travel F {π})) = record (limit (travel G {π})) ∧
      (∀ x ∈ B, ∀ y : X,
        (x,y,0) ∈ observation F {π} ↔ (x,y,0) ∈ observation G {π}) ∧
      observation F {π} ≠ observation G {π} := by
  classical
  obtain ⟨d,hd,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hB)
  let v := ‖d‖⁻¹ • d
  have hv : v ∈ (Submodule.span ℝ B)ᗮ := (Submodule.span ℝ B)ᗮ.smul_mem _ hd
  have ho : Orthonormal ℝ ((↑) : ({v} : Set X) → X) := by
    constructor
    · rintro ⟨u,(rfl : u = v)⟩
      exact norm_smul_inv_norm ne
    · intro a b h
      exact False.elim (h (Subsingleton.elim _ _))
  obtain ⟨S,e,hs,he⟩ := ho.exists_orthonormalBasis_extension
  let i : S := ⟨v,hs (mem_singleton _)⟩
  let f := Fintype.equivFin S
  obtain ⟨M,N,p,q,a,b,u,w,l,g,z⟩ := missed_axis (e.reindex f) (f i)
  refine ⟨M,N,p,q,a,b,u,w,l,fun x hx => g x ?_,z⟩
  rw [OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply,he,real_inner_comm]
  exact hv x (Submodule.subset_span hx)

assert_kernel_only nonspanning
assert_kernel_only all_return
assert_kernel_only trivial_record
assert_kernel_only destination
assert_kernel_only missed_axis

end AxisTest
end TetraStereo.Engine.RingSaddle.Passage.VariableTime
end
