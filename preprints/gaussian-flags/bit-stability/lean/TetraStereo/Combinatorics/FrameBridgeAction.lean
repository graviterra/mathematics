import TetraStereo.Combinatorics.FrameRealization

/-! # Exact action, time change and superposition on intrinsic seed paths

At nonpositive times the join is taken on forgotten matchings. Equality
at the first loss still retains the coordinate. No independence of
probability laws or existence of a represented geometry is needed.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section

variable {s t : Finset ℕ} {a b : Code}

theorem framePath_move (g : Perm) (ha : On s a) (r : ℝ) :
    framePath (actCode g a) r = transport g (framePath a r) := by
  obtain ⟨k,e,w,_,hw,rfl⟩ := ha.frameForm
  rw [moveFrame]
  apply Setoid.ext
  intro x y
  obtain ⟨x,rfl⟩ := (g*k).val.surjective x
  obtain ⟨y,rfl⟩ := (g*k).val.surjective y
  rw [framePath_frame _ _ _ hw]
  change _ ↔ (framePath _ r).r (g.val.symm (g.val (k.val x))) (g.val.symm (g.val (k.val y)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,framePath_frame _ _ _ hw]

theorem framePath_scale (a : Code) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    framePath (c • a) r = framePath a (r/c) := by
  have h : 0 < r / c ↔ 0 < r := by rw [lt_div_iff₀ hc,zero_mul]
  by_cases p : 0 < r
  · simp only [framePath,h,p,if_true,Pi.smul_apply,smul_eq_mul,div_le_iff₀ hc,
      mul_comm c]
  simp only [framePath,h,p,if_false,Pi.smul_apply,smul_eq_mul,← neg_div,div_lt_iff₀ hc,
    mul_comm c]

theorem exclusive_codes (d : Disjoint s t) (ha : On s a) (hb : On t b) (l : Label) :
    a l = 0 ∨ b l = 0 := by
  by_contra! h
  exact AlphabetPlacement.exclusive (ha.localized h.1).1 (hb.localized h.2).1 d

theorem framePath_add (d : Disjoint s t) (ha : On s a) (hb : On t b) (r : ℝ) :
    framePath (a+b) r =
      if 0 < r then framePath a r ⊓ framePath b r else framePath a r ⊔ framePath b r := by
  by_cases p : 0 < r
  · have h (l : Label) : r ≤ (a+b) l ↔ r ≤ a l ∨ r ≤ b l := by
      rcases exclusive_codes d ha hb l with e|e <;> simp [e,p.not_ge]
    simp only [framePath,if_pos p,h,or_and_right,and_or_left,exists_or,Set.setOf_or,sInf_union]
  have h (l : Label) : -r < (a+b) l ↔ -r < a l ∨ -r < b l := by
    rcases exclusive_codes d ha hb l with e|e <;> simp [e,p]
  simp only [framePath,if_neg p,h,or_and_right,and_or_left,exists_or,Set.setOf_or,sSup_union]

#print axioms framePath_move
#print axioms framePath_scale
#print axioms exclusive_codes
#print axioms framePath_add
end
end Graviterra.Seed
