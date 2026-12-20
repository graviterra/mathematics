import TetraStereo.Combinatorics.SeedSlices

/-! Telescope a finite strip budget. The top grid point is retained
in the grid but no probability at the right truncation edge is needed. -/
namespace Graviterra.Seed
open Set MeasureTheory RankForcing.Table
noncomputable section

theorem telescope {ι : Type} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (E : Set (ι → ℝ)) (j : ι) (bounds : ∀ x ∈ E, -(m:ℝ) ≤ x j ∧ x j < m)
    (F : ℤ → ℝ) {B : ℝ} (pos : ∀ k, 0 ≤ F k) (cap : ∀ k, F k ≤ B)
    (step : ∀ k ∈ meshIndices m, ν.real (E ∩ clip m j k) ≤ F k - F (k+1)) :
    ν.real E ≤ B := by
  let u := (m:ℤ)^2
  let D (k : ℤ) := E ∩ {x | (k:ℝ)/m ≤ x j}
  have high : D u = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h : (u:ℝ)/m = (m:ℝ) := by unfold u; push_cast; field_simp
    exact (bounds x hx.1).2.not_ge (h ▸ (show (u:ℝ)/m ≤ x j from hx.2))
  have go (n : ℕ) (hn : (n:ℤ) ≤ 2*u) : ν.real (D (u-n)) ≤ F (u-n) := by
    induction n with
    | zero => simpa [high] using pos u
    | succ n ih =>
      let k := u - (n.succ:ℤ)
      have ke : k+1 = u - n := by unfold k; omega
      have km : k ∈ meshIndices m := by
        rw [memMeshIndices,Finset.mem_Icc]
        change -u ≤ k ∧ k ≤ u
        unfold k
        omega
      have sub : D k ⊆ (E ∩ clip m j k) ∪ D (u-n) := by
        rintro x ⟨h,hx⟩
        rcases lt_or_ge (x j) (((k:ℝ)+1)/m) with a|a
        · exact Or.inl ⟨h,hx,a⟩
        · rw [← ke]
          exact Or.inr ⟨h,by simpa using a⟩
      have t := step k km
      rw [ke] at t
      exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
        ((add_le_add t (ih (by omega))).trans (by change _ ≤ F k; linarith)))
  have e : (↑(2*m^2 : ℕ) : ℤ) = 2*u := by unfold u; push_cast; rfl
  have all : E ⊆ D (u - (↑(2*m^2 : ℕ) : ℤ)) := by
    rw [e,show u - 2*u = -u by ring]
    have h : ((-u:ℤ):ℝ)/m = -(m:ℝ) := by unfold u; push_cast; field_simp
    exact fun x hx => ⟨hx,by rw [h]; exact (bounds x hx).1⟩
  exact (measureReal_mono all).trans ((go _ e.le).trans (cap _))

#print axioms telescope
end
end Graviterra.Seed
