import TetraStereo.Combinatorics.SlotFlat
import TetraStereo.Combinatorics.ShortLastFour

/-! # The sharper bound from stabilization through dimension four

A prime can be chosen beyond both the threshold for the original unit
configuration and the threshold for the target dimension. This converts
the projected cap into the corresponding intrinsic lattice bound.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {ι : Type} [Fintype ι] {d n : ℕ} {b : Fin 5 → Row (Fin n)} {F G : Finset (Fin n)}

theorem flat_cap_lattice (X : Configuration ι 5) (hu : UnitConfig X) (hd : d ≤ 4)
    (hk : 5 ≤ d + Module.finrank ℚ (LinearMap.ker (flatRead X))) :
    Fintype.card ι ≤ L d := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨M,hM⟩ := finite_eventual_reduction hu
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M (2^1048576 + 1))
    letI : Fact p.Prime := ⟨pr⟩
    obtain ⟨v,hv⟩ := flat_project X o hk (hM p (le_trans (le_max_left _ _) hp) pr)
    have large : 2^1048576 < p := by omega
    rw [← Last.through_four pr large d hd,← Short.wSizes_iff pr]
    let e := (Fintype.equivFin ι).symm
    exact ⟨v ∘ e,fun a ha i j => e.injective (hv (e ∘ a) ha i j)⟩

theorem double_cap_nine (hu : UnitConfig (fun i j => b j i)) (hf : Peak b F) (hg : Peak b G)
    (fg : F ≠ G) : (F ∩ G).card ≤ 9 := by
  by_cases big : 1 < (F ∩ G).card
  · have dim := double_kernel hf hg fg big
    have h := flat_cap_lattice (d:=3) (flatCloud b (F ∩ G))
      (unit_reindex hu (Function.Embedding.subtype (· ∈ F ∩ G))) (by decide) (by omega)
    rwa [Fintype.card_coe,three_exact] at h
  omega

assert_kernel_only flat_cap_lattice
assert_kernel_only double_cap_nine
#print axioms Zakharov.Lattice.flat_cap_lattice
#print axioms Zakharov.Lattice.double_cap_nine
end Zakharov.Lattice
