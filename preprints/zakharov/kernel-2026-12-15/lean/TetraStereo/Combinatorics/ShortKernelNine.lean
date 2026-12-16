import TetraStereo.Combinatorics.ShortKernelLine

/-!
# Small integral generators for the affine space on a balanced nine

A rank-three root already gives all four generators. In rank two
adjoin the ternary reading itself, independent by the plane obstruction.
-/
namespace Zakharov.Last
open Short ShortDimension Finset
variable {p : ℕ} [Fact p.Prime]

theorem nine_basis (hp : 2^1048576 < p) {X : Fin 9 → Fin 3 → ZMod p}
    (hX : EmptySimplexPacking.Hollow p X) (v : Row (Fin 9))
    (hv : Short.affine X v) (hb : ∀ i, (v i).natAbs ≤ 1)
    (hm : ∀ c : ℤ, #(univ.filter fun i => v i = c) ≤ 3) :
    ∃ A : Matrix (Fin 4) (Fin 9) ℤ, (∀ i j, (A i j).natAbs ≤ 2^297) ∧
      LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row ∧
      Submodule.span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row) =
        LinearMap.range (ev X) := by
  have basis : ∃ A : Matrix (Fin (3+1)) (Fin 9) ℤ,
      Rows 126 A ∧ ∀ i, affine X (A.row i) := by
    obtain ⟨t,ht,A,h⟩ := prime_root (d:=2) (by decide) (by decide) hp hX
    have lo : 2 ≤ t := by
      by_contra! low
      have le := small_line_prime (d:=2) hp hX h.1 h.2.1 h.2.2 (Nat.le_of_lt_succ low)
      rw [two] at le
      exact absurd le (by decide)
    rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
    · have ne : (fun i => (v i : ℚ)) ∉ integralRows A := fun mem =>
        line_independent hp hX v hv hb hm h
          (ShortMinors.saturated_mod A _ h.1.bound h.1.independent
            ((product 126 2).trans_lt (small_cost_prime hp (by decide))) v mem)
      obtain ⟨B,hi,ho,hs,hf⟩ := ShortExtend.extend A (cap 126) (affine X) v
        h.1.independent ne h.1.one h.1.small h.2.2
        (fun j => (hb j).trans (by decide +kernel)) hv
      exact ⟨B,⟨hi,ho,hs⟩,hf⟩
    · exact ⟨A,h.1,h.2.2⟩
  obtain ⟨A,ha,hf⟩ := basis
  have hi := ShortMinors.independent_mod A _ ha.bound ha.independent
    ((product 126 3).trans_lt (small_cost_prime hp (by decide)))
  refine ⟨A,?_,hi,?_⟩
  · intro i j
    cases i using Fin.cases with
    | zero => rw [ha.one]; decide +kernel
    | succ i =>
      exact (ha.small i j).trans ((box_mono le_rfl (cost_mono (by decide : 0 < 126)
        (show i.val ≤ 2 by omega))).trans (by decide +kernel))
  · apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨c,u,hu⟩ := hf i
      exact ⟨(c,u),funext fun j => (hu j).symm⟩
    · rw [finrank_span_eq_card hi,Fintype.card_fin]
      exact dim_le X

assert_kernel_only nine_basis
#print axioms Zakharov.Last.nine_basis
end Zakharov.Last
