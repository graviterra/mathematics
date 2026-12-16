import TetraStereo.Combinatorics.UniversalPoseRelaxRead

/-! # Simultaneous lifting of open and closed linear bounds

The extremal lower and upper values can come from different rows. At
coincidence every attaining bound must be closed. The lift stays in any
subfield containing the input bounds.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber
namespace FM

def Rel (s : Bool) (x y : ℝ) : Prop := if s then x < y else x ≤ y

theorem Rel.le {s x y} (h : Rel s x y) : x ≤ y := by
  cases s
  · exact h
  exact le_of_lt h

theorem Rel.strong {x y : ℝ} (s : Bool) (h : x < y) : Rel s x y := by
  cases s
  · exact h.le
  exact h

theorem Rel.trans {s t x y z} (a : Rel s x y) (b : Rel t y z) : Rel (s || t) x z := by
  cases s <;> cases t <;> simp [Rel] at * <;> linarith

theorem bridge {α : Type} (L U : List α) (b : α → ℝ) (s : α → Bool)
    (K : Subfield ℝ) (field : ∀ i ∈ L ++ U, b i ∈ K)
    (h : ∀ i ∈ L, ∀ j ∈ U, Rel (s i || s j) (b i) (b j)) :
    ∃ x ∈ K, (∀ i ∈ L, Rel (s i) (b i) x) ∧ ∀ j ∈ U, Rel (s j) x (b j) := by
  classical
  have left (i) (hi : i ∈ L) : b i ∈ K := field i (List.mem_append_left _ hi)
  have right (i) (hi : i ∈ U) : b i ∈ K := field i (List.mem_append_right _ hi)
  by_cases a : L.toFinset.Nonempty
  · obtain ⟨i,hi,lo⟩ := L.toFinset.exists_max_image b a
    simp only [List.mem_toFinset] at hi lo
    by_cases c : U.toFinset.Nonempty
    · obtain ⟨j,hj,up⟩ := U.toFinset.exists_min_image b c
      simp only [List.mem_toFinset] at hj up
      rcases (h i hi j hj).le.eq_or_lt with e|e
      · refine ⟨b i,left i hi,fun k hk => ?_,fun k hk => ?_⟩
        · rw [e]
          have t := h k hk j hj
          cases f : s k <;> cases g : s j <;> simp [Rel,f,g] at t ⊢ <;> linarith
        have t := h i hi k hk
        cases f : s i <;> cases g : s k <;> simp [Rel,f,g] at t ⊢ <;> linarith
      refine ⟨(b i+b j)/2,K.div_mem (K.add_mem (left i hi) (right j hj)) (by
        simp),fun k hk => Rel.strong _ ?_,fun k hk => Rel.strong _ ?_⟩
      · linarith only [e,lo k hk]
      linarith only [e,up k hk]
    exact ⟨b i+1,K.add_mem (left i hi) K.one_mem,
      fun k hk => Rel.strong _ (lt_of_le_of_lt (lo k hk) (lt_add_one _)),
      fun k hk => (c ⟨k,List.mem_toFinset.mpr hk⟩).elim⟩
  have nil (x : ℝ) (k) (hk : k ∈ L) : Rel (s k) (b k) x :=
    (a ⟨k,List.mem_toFinset.mpr hk⟩).elim
  by_cases c : U.toFinset.Nonempty
  · obtain ⟨j,hj,up⟩ := U.toFinset.exists_min_image b c
    simp only [List.mem_toFinset] at hj up
    exact ⟨b j-1,K.sub_mem (right j hj) K.one_mem,nil _,
      fun k hk => Rel.strong _ ((sub_one_lt _).trans_le (up k hk))⟩
  exact ⟨0,K.zero_mem,nil _,fun k hk => (c ⟨k,List.mem_toFinset.mpr hk⟩).elim⟩

assert_kernel_only bridge
end FM
end TetraStereo.Combinatorics.Universal.Patch.Fiber
