import TetraStereo.Combinatorics.ProductCopies
import TetraStereo.Combinatorics.ProductScale

/-! # A normalized sum is a single rescaled path on the copy alphabet -/
namespace Graviterra.LossGrid.Join
open Fintype CubeAdapt Radix SignedSelection Passage AlphabetPlacement GridMetric
  RankForcing RankForcing.Table
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    (c : Clock) {d : ℕ} (A : Fin d → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (q : Fin d → ℕ)
variable (v : ∀ i k, Fin (c.width k (card (copies A q i))) ↪ ℕ)
    (sep : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (v i k)) (Finset.univ.map (v j k)))
variable (hq : ∀ i, 0 < q i)

def packet {i : Fin d} {Q : Fin (q i) → ℝ → Setoid (A i)}
    (r : ∀ j, Path (Q j)) :
    Path (dilate (productPath Q) (Real.sqrt (q i))⁻¹) :=
  dilate_path (product_path r) _ (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq i)))

local notation "Y" => Family.series (universeOf h)

theorem normalized_read (i : Fin d) {Q : Fin (q i) → ℝ → Setoid (A i)}
    (r : ∀ j, Path (Q j)) :
    act (Sample.action h (move c (A := fun _ : Fin (q i) => A i) (v i)))
      (reading h c (v i) (packet A q hq (i := i) r)) =
    (Y).reading (Sample.meanOf (fun j : Fin (q i) =>
      sample h c (pos c A q v ⟨i,j⟩) (r j)) (List.ofFn id)) := by
  have ha : 0 < (Real.sqrt (q i))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq i))
  rw [reading_dilate h c (v i) (product_path r) _ ha,Sample.meanOf_read,Sample.normalized,List.length_ofFn]
  refine ((rigid (Sample.action h (move c (A := fun _ : Fin (q i) => A i) (v i)))).scale _ ha.le _).trans ?_
  exact congrArg (scale (realized (Y).target) _) (product_sum c (A := fun _ : Fin (q i) => A i)
    (v i) h r (List.nodup_ofFn.mpr Function.injective_id) (by simp [List.mem_ofFn]))

include sep in
theorem packet_tests {κ : Type} (b : κ → Fin d)
    {Q : ∀ j, Fin (q (b j)) → ℝ → Setoid (A (b j))} (r : ∀ j i, Path (Q j i)) :
    Sample.AllTests (fun j => sample h c (v (b j)) (packet A q hq (i := b j) (r j)))
      (fun j => Sample.meanOf (fun i : Fin (q (b j)) =>
        sample h c (pos c A q v ⟨b j,i⟩) (r j i)) (List.ofFn id)) := by
  obtain ⟨σ,z⟩ := Sample.assemble h (fun k i => Finset.univ.map (v i k)) sep
    (fun i => move c (A := fun _ : Fin (q i) => A i) (v i)) (fun _ _ => lift_scope _ _)
  apply Sample.action_tests σ
  intro j
  let p := packet A q hq (i := b j) (r j)
  have loc (k) : Located h (Finset.univ.map (v (b j) k)) ((sample h c (v (b j)) p).atStage k) :=
    ((Classical.choice (exists_code p)).package c (v (b j))).located h (fun _ => 1) k
  exact (z (b j) _ loc).trans (normalized_read h c A q v hq (b j) (r j))

#print axioms packet
#print axioms normalized_read
#print axioms packet_tests
end
end Graviterra.LossGrid.Join
