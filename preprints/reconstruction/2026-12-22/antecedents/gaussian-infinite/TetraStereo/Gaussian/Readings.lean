import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! The finite experiment of §1. The field labels outcomes. No field or
lattice for the Gaussian flags enters the construction. -/
noncomputable section
namespace Gaussian.Readings

variable {K : Type*} [Field K]

/-- The extra point of the projective line reports the second coordinate. -/
def reading : Option K → K × K → K
  | none, z => z.2
  | some c, z => z.1 + c * z.2

/-- Solve for both coordinates from the two reported values. The diagonal
case is unused. -/
def recover : Option K → Option K → K × K → K × K
  | none, none, z => z
  | none, some d, z => (z.2 - d * z.1, z.1)
  | some c, none, z => (z.1 - c * z.2, z.2)
  | some c, some d, z =>
    let y := (z.2 - z.1) / (d - c)
    (z.1 - c * y, y)

/-- Each ordered pair of distinct reports permutes all atoms. -/
def relabel (c d : Option K) (h : c ≠ d) : K × K ≃ K × K where
  toFun z := (reading c z, reading d z)
  invFun := recover c d
  left_inv := by
    rintro ⟨x, y⟩
    cases c with
    | none => cases d <;> simp_all [recover, reading]
    | some c =>
      cases d with
      | none => simp [recover, reading]
      | some d =>
        have hd : d - c ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg some e.symm))
        have hy : (x + d * y - (x + c * y)) / (d - c) = y := by
          rw [div_eq_iff hd]
          ring
        simp only [recover, reading, hy, add_sub_cancel_right]
  right_inv := by
    rintro ⟨u, v⟩
    cases c with
    | none => cases d <;> simp_all [recover, reading]
    | some c =>
      cases d with
      | none => simp [recover, reading]
      | some d =>
        have hd : d - c ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg some e.symm))
        simp only [recover, reading, sub_add_cancel, Prod.mk.injEq, true_and]
        calc
          _ = u + (v - u) / (d - c) * (d - c) := by ring
          _ = v := by rw [div_mul_cancel₀ _ hd, add_sub_cancel]

/-- Uniform input gives uniform independent reports for every pair, even
when the two output events group many symbols together. -/
theorem pair_mass [Fintype K] [DecidableEq K] (c d : Option K) (h : c ≠ d)
    (s t : Finset K) :
    ((Finset.univ.filter fun z : K × K => reading c z ∈ s ∧ reading d z ∈ t).card : ℝ) /
        Fintype.card (K × K) =
      (s.card / (Fintype.card K : ℝ)) * (t.card / (Fintype.card K : ℝ)) := by
  have he : (Finset.univ.filter fun z : K × K => reading c z ∈ s ∧ reading d z ∈ t) =
      (s ×ˢ t).map (relabel c d h).symm.toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, Finset.mem_product]
    rfl
  rw [he, Finset.card_map, Finset.card_product, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_mul, div_mul_div_comm]

/-- Any prescribed number of reports can be accommodated by a prime alphabet. -/
theorem arbitrarily_many (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ ∃ f : Fin N → ZMod p × ZMod p → ZMod p,
      ∀ i j, i ≠ j → Function.Bijective (fun z => (f i z, f j z)) := by
  obtain ⟨p, hN, hp⟩ := Nat.exists_infinite_primes (N - 1)
  letI : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (Fin N) ≤ Fintype.card (Option (ZMod p)) := by
    rw [Fintype.card_fin, Fintype.card_option, ZMod.card]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨p, hp, fun i => reading (e i), fun i j h =>
    (relabel (e i) (e j) (e.injective.ne h)).bijective⟩

#print axioms relabel
#print axioms pair_mass
#print axioms arbitrarily_many

end Gaussian.Readings
