import TetraStereo.Combinatorics.BundleRows
import TetraStereo.Combinatorics.LossReroute

/-! # A simultaneous chart change respects both kinds of bit cuts -/
namespace Graviterra.Bundle
open CubeAdapt GridMetric SignedSelection RankForcing RankForcing.Table SignedOrbit
noncomputable section
variable {ι : Type} {b : ι → ℕ} {n : ℕ}
    (z : (Σ i, Fin (b i)) ≃ Fin n)

    (u : Fin n ↪ ℕ) (p : ∀ i, Equiv.Perm (Word (b i)))

def blockPerm : Equiv.Perm (Word n) :=
  ((pack z).symm.trans (Equiv.piCongrRight p)).trans (pack z)

theorem at_row (x : World) (i : ι) :
    (lifted u (blockPerm z p)).val x ∘ ((port z i).trans u) =
      p i (x ∘ ((port z i).trans u)) := by
  funext j
  change (lifted u (blockPerm z p)).val x (u (port z i j)) = _
  rw [lifted_at]
  exact bit z ((Equiv.piCongrRight p) ((pack z).symm (x ∘ u))) i j

lemma rest (i : ι) (x y : World) :
    SignedSelection.outside (Finset.univ.map ((port z i).trans u)) x y ↔
      SignedSelection.outside (Finset.univ.map u) x y ∧
      ∀ j, j ≠ i → x ∘ ((port z j).trans u) = y ∘ ((port z j).trans u) := by
  constructor
  · intro a
    constructor
    · intro k hk
      exact a k (fun d => by
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp d
        exact hk (Finset.mem_map.mpr ⟨port z i j,Finset.mem_univ _,rfl⟩))
    intro j hj
    funext k
    exact a (u (port z j k)) fun d => by
      obtain ⟨l,_,e⟩ := Finset.mem_map.mp d
      exact hj (congrArg Sigma.fst (z.injective (u.injective e))).symm
  rintro ⟨a,f⟩ k hk
  by_cases d : k ∈ Finset.univ.map u
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp d
    obtain ⟨⟨r,t⟩,rfl⟩ := z.surjective j
    have ne : r ≠ i := by
      rintro rfl
      exact hk (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩)
    exact congrFun (f r ne) t
  exact a _ d

lemma fixed_outside {m : ℕ} (v : Fin m ↪ ℕ) (q : Equiv.Perm (Word m)) (x y : World) :
    SignedSelection.outside (Finset.univ.map v) ((lifted v q).val x) ((lifted v q).val y) ↔
      SignedSelection.outside (Finset.univ.map v) x y := by
  have a := (lift_scope v q).1.outside
  constructor <;> intro h k hk <;> specialize h k hk
  · rwa [a x k hk,a y k hk] at h
  rw [a x k hk,a y k hk]
  exact h

theorem keeps_rest (i : ι) (x y : World) :
    SignedSelection.outside (Finset.univ.map ((port z i).trans u)) x y ↔
      SignedSelection.outside (Finset.univ.map ((port z i).trans u))
        ((lifted u (blockPerm z p)).val x) ((lifted u (blockPerm z p)).val y) := by
  rw [rest,rest,fixed_outside]
  simp only [at_row,Equiv.apply_eq_iff_eq]

#print axioms at_row
#print axioms keeps_rest
end
end Graviterra.Bundle
