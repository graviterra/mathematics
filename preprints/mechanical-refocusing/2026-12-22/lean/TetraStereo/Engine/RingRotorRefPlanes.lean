import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTwo

/-!
# Every pooled destination lies on one of two parallel affine planes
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


theorem quiet_perp (ha : A.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (hp : ∀ d k, Resonance A T L d k → ⟪d,y⟫_ℝ = ⟪d,x⟫_ℝ) :
    y-x ∈ (quiet A T L)ᗮ := by
  have inc : quiet A T L ≤ LinearMap.ker (innerSL ℝ (y-x)).toLinearMap := by
    rw [quiet_eq_span ha hl hn]
    refine Submodule.span_le.mpr ?_
    rintro d ⟨k,hd⟩
    change ⟪y-x,d⟫_ℝ = 0
    rw [real_inner_comm,inner_sub_right,hp d k hd,sub_self]
  intro d hd
  rw [real_inner_comm]
  exact inc hd

theorem two_planes (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0) :
    ∃ u ∈ closure L, ∀ x y, Edge (limit (travel F L)) x y →
      y-x ∈ (quiet A T (closure L))ᗮ ∨
      y-(r.complete.atTime u (x,0)).1 ∈ (quiet A T (closure L))ᗮ := by
  obtain ⟨u,hu,hs⟩ := two_patterns r hl
  let S := (quiet A T (closure L))ᗮ
  let Z (x : X) := (r.complete.atTime u (x,0)).1
  have hz : Continuous Z :=
    ((r.complete.at_continuous r.regular u).comp (continuous_id'.prodMk continuous_const)).fst
  have he : observation F L ⊆ {z : Ticket X | z.2.1 - z.1 ∈ S ∨ z.2.1 - Z z.1 ∈ S} := by
    apply closure_minimal
    · rintro ⟨x,y,b⟩ ⟨_,⟨q,v,t,m,ht,rfl,rfl,rfl⟩,_⟩
      rcases hs t (subset_closure ht) with p|p
      · left
        refine quiet_perp r.symm hl hn fun d k a => ?_
        have e := (r.axis _ _ a).reads (a.times t (subset_closure ht)) _ _ m
        rw [p d k a,one_mul] at e
        exact e
      · right
        refine quiet_perp r.symm hl hn fun d k a => ?_
        have e := (r.axis _ _ a).reads (a.times t (subset_closure ht)) _ _ m
        have f := (r.axis _ _ a).reads (a.times u hu) _ _ (r.complete.run (q 0,0))
        rw [p d k a] at e
        rw [r.complete.start] at f
        exact e.trans f.symm
    · exact (S.closed_of_finiteDimensional.preimage
        (show Continuous (fun z : Ticket X => z.2.1-z.1) by fun_prop)).union
        (S.closed_of_finiteDimensional.preimage
        (show Continuous (fun z : Ticket X => z.2.1-Z z.1) by fun_prop))
  refine ⟨u,hu,?_⟩
  rintro x y ⟨b,hb⟩
  exact @he (x,y,b) hb

theorem binary_missed (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0)
    (hm : d ∈ missed F L) (x : X) (B : ℝ) :
    ∃ a : ℝ, ∀ y ∈ cloud F L x B, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  rw [r.missed_eq] at hm
  obtain ⟨u,_,hu⟩ := two_planes r hl hn
  refine ⟨⟪d,(r.complete.atTime u (x,0)).1-x⟫_ℝ,fun y hy => ?_⟩
  rcases hu x y (cloud.edge hy) with he|he
  · exact Or.inl (he d hm)
  · have hz := he d hm
    rw [inner_sub_right] at hz
    exact Or.inr (by rw [inner_sub_right,inner_sub_right,sub_eq_zero.mp hz])

assert_kernel_only quiet_perp
assert_kernel_only two_planes
assert_kernel_only binary_missed

end TetraStereo.Engine.RingSaddle.Passage
end
