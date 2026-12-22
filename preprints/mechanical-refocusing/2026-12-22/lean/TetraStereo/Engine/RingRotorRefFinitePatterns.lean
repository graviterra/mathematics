import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCloud

/-!
# Finite patterns for a binary linear reading

The scale may depend on the direction. Even when it vanishes, a test on
spanning vectors leaves only finitely many normalized readings on their span.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.FiniteCloud

open Set Filter
open scoped InnerProductSpace Topology

variable {I J X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def rank (v : I → X) := Module.finrank ℝ (Submodule.span ℝ (range v))

theorem select [FiniteDimensional ℝ X] (v : I → X) :
    ∃ j : Fin (rank v) → I, Submodule.span ℝ (range (v ∘ j)) =
      Submodule.span ℝ (range v) := by
  obtain ⟨w,hw,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range v)
  choose j hj using hw
  exact ⟨j,by rw [show v ∘ j = w from funext hj,hs]⟩

theorem rank_le [FiniteDimensional ℝ X] (v : I → X) :
    rank v ≤ Module.finrank ℝ X :=
  Submodule.finrank_le _

/-- We retain a vector representative for each realizable Boolean word.
Unused words are harmless. -/
theorem patterns (v : J → X) :
    ∃ R : (J → Bool) → X, ∀ d : X, ∀ a : ℝ,
      (∀ j, ⟪d,v j⟫_ℝ = 0 ∨ ⟪d,v j⟫_ℝ = a) →
      ∃ b, ∀ w ∈ Submodule.span ℝ (range v), ⟪d,w⟫_ℝ = a * ⟪R b,w⟫_ℝ := by
  classical
  let realizes := fun (b : J → Bool) (p : X) => ∀ j, ⟪p,v j⟫_ℝ = if b j then 1 else 0
  have pick (b : J → Bool) : ∃ p, (∃ u, realizes b u) → realizes b p := by
    by_cases h : ∃ u, realizes b u
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose R hR using pick
  refine ⟨R,fun d a hd => ?_⟩
  let b := fun j => decide (⟪d,v j⟫_ℝ ≠ 0)
  have hr : realizes b (R b) := by
    apply hR
    refine ⟨a⁻¹ • d,fun j => ?_⟩
    rw [real_inner_smul_left]
    simp only [b,decide_eq_true_eq]
    split
    · rename_i hn
      have he := (hd j).resolve_left hn
      rw [he,inv_mul_cancel₀ (he ▸ hn : a ≠ 0)]
    · rename_i hz
      rw [not_ne_iff.mp hz,mul_zero]
  have inc : Submodule.span ℝ (range v) ≤
      LinearMap.ker (innerSL ℝ (d - a • R b)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪d - a • R b,v j⟫_ℝ = 0
    rw [inner_sub_left,real_inner_smul_left,hr j]
    simp only [b,decide_eq_true_eq]
    split
    · rename_i hn
      rw [(hd j).resolve_left hn,mul_one,sub_self]
    · rename_i hz
      rw [not_ne_iff.mp hz,mul_zero,sub_self]
  refine ⟨b,fun w hw => ?_⟩
  have he : ⟪d - a • R b,w⟫_ℝ = 0 := inc hw
  rwa [inner_sub_left,real_inner_smul_left,sub_eq_zero] at he

omit [InnerProductSpace ℝ X] in
/-- One point in the given window works simultaneously for every test.
If an analytic function has finite image locally, it is constant globally. -/
theorem generic [NormedSpace ℝ X] [Fintype J] (g : J → X → ℝ)
    (ha : ∀ j, AnalyticOnNhd ℝ (g j) univ) {P : X → Prop} {p : X}
    (hp : ∀ᶠ u in 𝓝 p, P u) {D : Set ℝ} (hd : D.Finite) :
    ∃ u, P u ∧ ∀ j, g j u ∈ D → ∀ z, g j z = g j 0 := by
  classical
  have aux (S : Finset J) :
      ∃ q, ∀ᶠ u in 𝓝 q, P u ∧ ∀ j ∈ S, g j u ∈ D → ∀ z, g j z = g j 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨p,hp.mono fun _ hu => ⟨hu,by simp⟩⟩
    | @insert j S _ ih =>
      obtain ⟨q,hq⟩ := ih
      by_cases h : ∀ᶠ u in 𝓝 q, g j u ∈ D
      · have hc := finite_locally hd ((ha j) q (mem_univ _)).continuousAt h
        have he := (ha j).eq_of_eventuallyEq (g := fun _ => g j q)
          (fun _ _ => analyticAt_const) hc
        refine ⟨q,hq.mono fun u hu => ⟨hu.1,fun i hi ht => ?_⟩⟩
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact fun z => (congrFun he z).trans (congrFun he 0).symm
        · exact hu.2 i hi ht
      · obtain ⟨r,hr,hq'⟩ := ((not_eventually.mp h).and_eventually hq.eventually_nhds).exists
        have hout : ∀ᶠ u in 𝓝 r, g j u ∉ D :=
          ((ha j) r (mem_univ _)).continuousAt.eventually
            (hd.isClosed.isOpen_compl.mem_nhds hr)
        refine ⟨r,(hq'.and hout).mono fun u hu => ⟨hu.1.1,fun i hi ht => ?_⟩⟩
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact (hu.2 ht).elim
        · exact hu.1.2 i hi ht
  obtain ⟨q,hq⟩ := aux Finset.univ
  exact ⟨q,hq.self_of_nhds.1,fun j => hq.self_of_nhds.2 j (Finset.mem_univ _)⟩

assert_kernel_only select
assert_kernel_only rank_le
assert_kernel_only patterns
assert_kernel_only generic

end TetraStereo.Engine.RingSaddle.Passage.FiniteCloud
end
