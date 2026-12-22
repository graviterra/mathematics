import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteGrid

/-! # Finite subfamilies of times deciding the entire survey against a fixed reference -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.TimeTest

open Set Filter Endpoint Refocus SpringRange
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L M : Set ℝ} {B : Set X}
  {h : ℝ} {x y : X}

omit [FiniteDimensional ℝ X] in
theorem shrink (hs : M ⊆ L) : quiet A T L ≤ quiet A T M := by
  rintro d ⟨q,v,hq,hv,m,h⟩
  exact ⟨q,v,hq,hv,m,fun t ht => h t (hs ht)⟩

omit [FiniteDimensional ℝ X] in
theorem drop (hc : quiet A T L = ⊥) (hw : quiet A T M ≠ ⊥) :
    ∃ t ∈ L, quiet A T (insert t M) < quiet A T M := by
  obtain ⟨d,⟨q,v,hq,hv,m,h⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have fail : ¬ ∀ t ∈ L, q |t| = 0 ∧ ∀ s ∈ Icc 0 |t|, T (q s) = 0 := by
    intro ht
    have he : d ∈ quiet A T L := ⟨q,v,hq,hv,m,ht⟩
    rw [hc] at he
    exact ne he
  obtain ⟨t,ht⟩ := not_forall.mp fail
  obtain ⟨ht,hn⟩ := Classical.not_imp.mp ht
  refine ⟨t,ht,lt_of_le_not_ge (shrink (subset_insert _ _)) (fun ge => ?_)⟩
  obtain ⟨w,u,hw,hu,mw,he⟩ := ge (show d ∈ quiet A T M from ⟨q,v,hq,hv,m,h⟩)
  have eq : q = w := funext fun s =>
    (m.unique A.contDiff mw (hq.trans hw.symm) (hv.trans hu.symm) s).1
  rw [eq] at hn
  exact hn (he t (mem_insert _ _))

theorem small (hc : quiet A T L = ⊥) (S : Finset ℝ) (hs : (↑S : Set ℝ) ⊆ L)
    (k : ℕ) (hr : Module.finrank ℝ (quiet A T (↑S : Set ℝ)) ≤ k) :
    ∃ B : Finset ℝ, S ⊆ B ∧ (↑B : Set ℝ) ⊆ L ∧ B.card ≤ S.card + k ∧
      quiet A T (↑B : Set ℝ) = ⊥ := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨S,Finset.Subset.refl S,hs,le_rfl,Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)⟩
  | succ k ih =>
    by_cases hw : quiet A T (↑S : Set ℝ) = ⊥
    · exact ⟨S,Finset.Subset.refl S,hs,by omega,hw⟩
    obtain ⟨t,ht,hlt⟩ := drop hc hw
    have h' := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨B,hb,hm,hk,hq⟩ := ih (insert t S)
      (by rw [Finset.coe_insert]; exact insert_subset ht hs)
      (by rw [Finset.coe_insert]; omega)
    have c := Finset.card_insert_le t S
    exact ⟨B,(Finset.subset_insert t S).trans hb,hm,by omega,hq⟩

theorem support {t : ℝ} (ht : t ∈ AddSubgroup.closure L) :
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ L ∧ t ∈ AddSubgroup.closure (↑S : Set ℝ) := by
  classical
  apply AddSubgroup.closure_induction
    (p := fun t _ => ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ L ∧
      t ∈ AddSubgroup.closure (↑S : Set ℝ)) _ _ _ _ ht
  · intro x hx
    exact ⟨{x},by simpa,AddSubgroup.subset_closure (by simp)⟩
  · exact ⟨∅,by simp,zero_mem _⟩
  · rintro a b _ _ ⟨S,hs,ha⟩ ⟨B,hb,hb'⟩
    refine ⟨S ∪ B,?_,?_⟩
    · rw [Finset.coe_union]; exact union_subset hs hb
    rw [Finset.coe_union]
    exact add_mem (AddSubgroup.closure_mono subset_union_left ha)
      (AddSubgroup.closure_mono subset_union_right hb')
  · rintro a _ ⟨S,hs,ha⟩
    exact ⟨S,hs,neg_mem ha⟩

omit [FiniteDimensional ℝ X] in
theorem generates (hw : resonantSpace A T L ≠ ⊥) :
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ L ∧
      AddSubgroup.closure (↑S : Set ℝ) = AddSubgroup.closure L := by
  have res : ∃ d k, Resonance A T L d k := by
    by_contra! no
    apply hw
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro d ⟨k,u⟩
    exact (no d k u).elim
  obtain ⟨d,k,u⟩ := res
  have nd : ¬Dense (AddSubgroup.closure L : Set ℝ) := by
    intro dense
    have eq := closed_zero u.times (dense ((Real.pi/2)/k))
    rw [mul_div_cancel₀ _ u.positive.ne',Real.sin_pi_div_two] at eq
    exact one_ne_zero eq
  obtain ⟨a,ha⟩ := (AddSubgroup.closure L).dense_or_cyclic.resolve_left nd
  obtain ⟨S,hs,he⟩ := support (L := L) (t := a) (by rw [ha]; exact AddSubgroup.subset_closure (mem_singleton a))
  refine ⟨S,hs,le_antisymm (AddSubgroup.closure_mono hs) ?_⟩
  rw [ha]
  intro z hz
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_closure_singleton.mp hz
  exact (AddSubgroup.closure (↑S : Set ℝ)).zsmul_mem he n

assert_kernel_only shrink
assert_kernel_only drop
assert_kernel_only small
assert_kernel_only support
assert_kernel_only generates
end TetraStereo.Engine.RingSaddle.Passage.TimeTest
end
