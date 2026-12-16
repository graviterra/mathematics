import TetraStereo.Combinatorics.ThreeCover
import TetraStereo.Combinatorics.ThreeSafe

/-! # Confinement of quartic relations to three maximal supports -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable [Fact p.Prime] [NeZero n] {κ : Type} [Fintype κ] {z : κ → Fin 5 → ℤ}

theorem three_bound {d : ℕ} (bound : QuadraticBound p d)
    (ho : HollowImage b) (hv : Hollow p (cloud p b))
    (hn : 92 + d < n) (hmin : 102 < n) (hf : Peak b F) (hg : Peak b G) (hh : Peak b H)
    (keep : ∀ x, Carried b (F ∪ G ∪ H) (z x))
    {w : Fin n ⊕ κ → ZMod p} (hw : Kills (marked (cloud p b) z) w 5)
    (i : Fin n) (hi : i ∉ F ∪ G ∪ H) : w (Sum.inl i) = 0 := by
  let S := F ∪ G ∪ H
  let v := cloud p b
  let V := marked v z
  let inc : Fin n ↪ Fin n ⊕ κ := ⟨Sum.inl,Sum.inl_injective⟩
  have safe (l) (hl : l ∉ S) : Safe V (inc l) := carried_safe hv keep hl
  have big : 62 + (d + 30) < Fintype.card (Fin n) := by rw [Fintype.card_fin];omega
  by_cases small : S.card ≤ 60
  · have count : 42 < Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    let t (j : Fin Sᶜ.card) := inc (Sᶜ.equivFin.symm j).val
    have inj : Function.Injective t := fun _ _ e =>
      Sᶜ.equivFin.symm.injective (Subtype.ext (inc.injective e))
    exact localize hw t inj (fun j => safe _ (mem_compl.mp (Sᶜ.equivFin.symm j).property))
      count (safe i hi)
  apply defect_localize (S:=S) _ big inc (fun _ => rfl) safe hw (safe i hi)
  obtain ⟨f,ff,fz⟩ := section_of_peak (p:=p) ho hf
  obtain ⟨g,gg,gz⟩ := section_of_peak (p:=p) ho hg
  obtain ⟨k,kk,kz⟩ := section_of_peak (p:=p) ho hh
  have cover (i) (hi : i ∈ S) : f i = 0 ∨ g i = 0 ∨ k i = 0 := by
    rcases mem_union.mp hi with t | h
    · exact (mem_union.mp t).elim (fun u => .inl (fz i u)) (fun u => .inr (.inl (gz i u)))
    exact .inr (.inr (kz i h))
  by_cases af : 20 < (S.filter (fun i => f i = 0)).card
  · exact section_defect bound hv ff gg kk af cover
  by_cases ag : 20 < (S.filter (fun i => g i = 0)).card
  · apply section_defect bound hv gg ff kk ag
    intro j hj
    exact or_left_comm.mp (cover j hj)
  have ak : 20 < (S.filter (fun i => k i = 0)).card := by
    have cf : F.card ≤ 20 := (card_le_card (show F ⊆ S.filter (fun i => f i = 0) from
      fun j hj => mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hj),fz j hj⟩)).trans
        (le_of_not_gt af)
    have cg : G.card ≤ 20 := (card_le_card (show G ⊆ S.filter (fun i => g i = 0) from
      fun j hj => mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hj),gz j hj⟩)).trans
        (le_of_not_gt ag)
    have ch : H.card ≤ (S.filter (fun i => k i = 0)).card :=
      card_le_card fun j hj => mem_filter.mpr ⟨mem_union_right _ hj,kz j hj⟩
    have ab := card_union_le F G
    have abc : S.card ≤ (F ∪ G).card + H.card := card_union_le _ _
    omega
  apply section_defect bound hv kk ff gg ak
  intro j hj
  exact or_comm.mp (or_assoc.mpr (cover j hj))

theorem three_119 (ho : HollowImage b) (hv : Hollow p (cloud p b)) (hn : 119 ≤ n)
    (hf : Peak b F) (hg : Peak b G) (hh : Peak b H)
    (keep : ∀ x, Carried b (F ∪ G ∪ H) (z x))
    {w : Fin n ⊕ κ → ZMod p} (hw : Kills (marked (cloud p b) z) w 5)
    (i : Fin n) (hi : i ∉ F ∪ G ∪ H) : w (Sum.inl i) = 0 :=
  three_bound (d:=26) (fun {_} _ {_} h => three_quadratic_cap h)
    ho hv (by omega) (by omega) hf hg hh keep hw i hi

assert_kernel_only three_bound
assert_kernel_only three_119
#print axioms Zakharov.Lattice.three_119
end Zakharov.Lattice
