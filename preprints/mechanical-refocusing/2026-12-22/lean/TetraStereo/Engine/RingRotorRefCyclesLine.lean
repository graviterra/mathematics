import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesNecessary

/-! # The exact common-schedule class on one reversing line -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U Z : X → ℝ} {d : X} {L M : Set ℝ} {k : ℝ} {A B : X →L[ℝ] X}

open SpringRange
variable {j τ : ℝ}

theorem true_line (r : Split F U A B) (u : Resonance A B L d k) (hf : changesSign L k)
    (line : resonantSpace A B L ≤ Submodule.span ℝ {d}) {a : ℝ} (ha : a ∈ spectrum L true)
    (eq : ∀ x, F x - G x = ((a-k^2)*⟪d,x⟫_ℝ) • d) :
    (∃ V, Work G V) ∧ observation F L = observation G L := by
  obtain ⟨j,hj,rfl,times,flip⟩ := ha
  let D : X →L[ℝ] X := (k^2-j^2) • (innerSL ℝ d).smulRight d
  have ed (x : X) : D x = ((k^2-j^2)*⟪d,x⟫_ℝ) • d := by simp [D,smul_smul]
  have sy : D.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ
    rw [ed,ed,real_inner_smul_left,real_inner_smul_right,real_inner_comm x d]
    ring
  have s : Split G (U + quadratic D) (A+D) B := by
    have e : G = fun x => F x + D x := by
      funext x
      have l := eq x
      change G x = F x + D x
      rw [ed,← neg_sub (j^2),neg_mul,neg_smul,← l]
      abel
    rw [e]
    exact add_split r sy
  have w : Resonance (A+D) B L d j := by
    refine ⟨u.unit,u.dark,hj,?_,times⟩
    rw [ContinuousLinearMap.add_apply,u.mode,ed,u.unit]
    module
  have same := s.same_signs u w (iff_of_true hf (flip.mpr rfl))
  have mem (x) : F x - G x ∈ quiet A B L := by
    rw [eq]
    exact Submodule.smul_mem _ _ u.mem
  obtain ⟨h,hl,rev⟩ := hf
  have hn : h ≠ 0 := by rintro rfl; norm_num at rev
  have unique (x y : X) (inl : x-y ∈ quiet A B L) (test : ⟪d,x⟫_ℝ = ⟪d,y⟫_ℝ) : x = y := by
    rw [quiet_eq_span r.symm hl hn] at inl
    apply sub_eq_zero.mp
    exact (span_read u.unit (line inl)).trans (by rw [inner_sub_right,test,sub_self,zero_smul])
  refine ⟨⟨_,s.work⟩,(r.phase_iff s.complete s.regular s.work).mpr ?_⟩
  intro t ht
  funext z
  have mf := r.complete.run z
  have mg := s.complete.run z
  have hd := r.same_outside hl hn mem mf mg
    (by rw [r.complete.start,s.complete.start,sub_self]; exact Submodule.zero_mem _)
    (by rw [r.complete.start,s.complete.start,sub_self]; exact Submodule.zero_mem _) t
  have a := (r.axis _ _ u).reads (u.times t ht)
  have b := (s.axis _ _ w).reads (times t ht)
  change r.complete.flow z t = s.complete.flow z t
  exact Prod.ext (unique _ _ hd.1 (by rw [a _ _ mf,b _ _ mg,r.complete.start,s.complete.start,same t ht]))
    (unique _ _ hd.2 (by rw [a.velocity mf,b.velocity mg,r.complete.start,s.complete.start,same t ht]))

theorem line_iff (r : Split F U A B) (h₀ : F 0 = 0)
    (u : Resonance A B L d k) (hf : changesSign L k)
    (line : resonantSpace A B L ≤ Submodule.span ℝ {d})
    (g : grid L τ) (hp : 0 < τ) :
    ((∃ V, Work G V) ∧ observation F L = observation G L) ↔
    ∃ a ∈ lattice τ true, ∀ x, F x - G x = ((a-k^2)*⟪d,x⟫_ℝ) • d := by
  rw [← spectrum_eq g hp]
  exact ⟨fun ⟨⟨_,hv⟩,he⟩ => necessary_line r h₀ u hf line hv he,
    fun ⟨_,ha,eq⟩ => true_line r u hf line ha eq⟩

assert_kernel_only true_line
assert_kernel_only line_iff

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
