import TetraStereo.Combinatorics.PositiveSchedules

/-! # Comparing two routings on their common domain

The measurements are functions of the inverse route. Agreement on K
therefore controls every observable on the common *image* of K.
Both the cube labelling and the initial chart can change with the stage.
-/
namespace Graviterra.FrameRoute
open FairBridge Fintype BorrowedBit
noncomputable section

variable {A J : Type} [Fintype A] [Fintype J]

theorem rate_outside {f g : A → Bool} (K : Finset A) (h : ∀ a ∈ K, f a = g a) :
    rate f g ≤ 1 - (K.card : ℝ) / card A := by
  classical
  have e : mismatch f g + K.card ≤ card A := by
    let B := Finset.univ.filter fun a => f a ≠ g a
    have d : Disjoint B K := Finset.disjoint_left.mpr fun a ha hk =>
      (Finset.mem_filter.mp ha).2 (h a hk)
    change B.card + K.card ≤ _
    rw [← Finset.card_union_of_disjoint d]
    exact Finset.card_le_univ _
  rw [rate,le_sub_iff_add_le,← add_div]
  rcases (Nat.zero_le (card A)).eq_or_lt with z|p
  · simp [← z]
  rw [div_le_iff₀ (by exact_mod_cast p : (0:ℝ) < card A),one_mul]
  exact_mod_cast e

def routed (e : A ≃ Bits J) (p : Equiv.Perm (Bits J)) (f : Equiv.Perm A) :=
  p.trans (e.symm.trans (f.trans e))

omit [Fintype A] [Fintype J] in
theorem common_image (e : A ≃ Bits J) (p : Equiv.Perm (Bits J)) {f g : Equiv.Perm A}
    {K : Finset A} (h : ∀ a ∈ K, f a = g a)
    (x : Bits J) (hx : x ∈ K.map (f.trans e).toEmbedding) :
    (routed e p f).symm x = (routed e p g).symm x := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  change p.symm (e (f.symm (e.symm (e (f a))))) = p.symm (e (g.symm (e.symm (e (f a)))))
  rw [e.symm_apply_apply,f.symm_apply_apply,h a ha,g.symm_apply_apply]

theorem common_rate [DecidableEq J] (e : A ≃ Bits J) (p : Equiv.Perm (Bits J))
    {f g : Equiv.Perm A} {K : Finset A} (h : ∀ a ∈ K, f a = g a) (i : J) :
    rate (answer (routed e p f) i) (answer (routed e p g) i) ≤ 1 - (K.card : ℝ) / card A := by
  have u := rate_outside (f := answer (routed e p f) i) (g := answer (routed e p g) i)
    (K.map (f.trans e).toEmbedding) (fun x hx => congrFun (common_image e p h x hx) i)
  rwa [Finset.card_map,← card_congr e] at u

#print axioms rate_outside
#print axioms common_image
#print axioms common_rate
end
end Graviterra.FrameRoute
