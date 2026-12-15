import TetraStereo.Combinatorics.EmptySimplexDuality
import Mathlib.Data.Nat.Log

/-!
# Ordinary empty simplices and the logarithmic question

The extremum is expressed via elementary ranks. Here d is the affine
dimension, so the number of vertices is d+1. No prime is fixed in advance.
-/
namespace EmptySimplex
open EmptySimplexPacking Finset

variable {p r n d t m b : ℕ}

theorem hollow_iff_one [Fact p.Prime] {v : Fin n → Vec p r} :
    Hollow p v ↔ Safe p 1 v := by
  rw [layers_iff (Fact.out : p.Prime).pos vector_exp]
  constructor
  · intro hv j hj a ha i l
    interval_cases j
    · apply Subtype.ext
      have hem (m : Fin p) : (a m).val = ∅ :=
        card_eq_zero.mp (mem_powersetCard.mp (a m).property).2
      rw [hem,hem]
    · have hsing (m : Fin p) : ∃ x, (a m).val = {x} :=
        card_eq_one.mp (mem_powersetCard.mp (a m).property).2
      choose f hf using hsing
      have hz : ∑ m, v (f m) = 0 := by simpa only [readout,hf,sum_singleton] using ha
      exact Subtype.ext (by rw [hf, hf, hv f hz i l])
  · intro h a ha i j
    let singleton (m : Fin p) : ↥(layer n 1) :=
      ⟨{a m}, mem_powersetCard.mpr ⟨subset_univ _,card_singleton _⟩⟩
    have hz : ∑ l, readout v (singleton l) = 0 := by
      simpa only [singleton,readout,sum_singleton] using ha
    have he := congrArg Subtype.val (h 1 le_rfl singleton hz i j)
    exact singleton_inj.mp he

theorem ordinary_duality [Fact p.Prime] :
    Possible (d+1) 2 p t ↔
    t ≤ d ∧ ∃ v : Fin (d+1) → Vec p (d-t), Hollow p v := by
  rw [rank_iff_safe (k := 1)]
  simp_rw [hollow_iff_one]

def Block (n r : ℕ) := ∃ p : ℕ, p.Prime ∧ ∃ v : Fin n → Vec p r, Hollow p v

theorem binary_block (h : n ≤ 2^r) : Block n r := by
  have hc : Fintype.card (Fin n) ≤ Fintype.card (Vec 2 r) := by
    simpa [Vec,Fintype.card_fun,ZMod.card] using h
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨2,Nat.prime_two,v,?_⟩
  intro a ha i j
  rw [Fin.sum_univ_two] at ha
  have ht : v (a 0) = v (a 1) := by
    apply add_right_cancel (b := v (a 1))
    have hz := vector_exp (v (a 1))
    rw [two_nsmul] at hz
    exact ha.trans hz.symm
  have he := v.injective ht
  fin_cases i <;> fin_cases j <;> simp [he]

theorem block_cap (h : Block n r) : n ≤ 4^r := by
  obtain ⟨p,hp,v,hv⟩ := h
  letI := Fact.mk hp
  simpa using Contraction.weak_bound hv

theorem block_exists (d : ℕ) : ∃ r, Block (d+1) r :=
  ⟨d,binary_block (Nat.lt_two_pow_self (n := d))⟩

noncomputable def deficit (d : ℕ) : ℕ := by
  classical
  exact Nat.find (block_exists d)

theorem deficit_spec (d : ℕ) : Block (d+1) (deficit d) := by
  classical
  exact Nat.find_spec (block_exists d)

theorem deficit_min (h : Block (d+1) r) : deficit d ≤ r := by
  classical
  exact Nat.find_min' (block_exists d) h

theorem deficit_le (d : ℕ) : deficit d ≤ d :=
  deficit_min (binary_block (Nat.lt_two_pow_self (n := d)))

noncomputable def maximumRank (d : ℕ) : ℕ := d - deficit d

theorem attains (d : ℕ) :
    ∃ p : ℕ, p.Prime ∧ Possible (d+1) 2 p (maximumRank d) := by
  obtain ⟨p,hp,v,hv⟩ := deficit_spec d
  letI := Fact.mk hp
  refine ⟨p,hp,ordinary_duality.mpr ⟨Nat.sub_le _ _, ?_⟩⟩
  rw [maximumRank, Nat.sub_sub_self (deficit_le d)]
  exact ⟨v,hv⟩

theorem maximal [Fact p.Prime] (h : Possible (d+1) 2 p t) : t ≤ maximumRank d := by
  obtain ⟨ht,v,hv⟩ := ordinary_duality.mp h
  have hle := deficit_min (show Block (d+1) (d-t) from ⟨p,Fact.out,v,hv⟩)
  unfold maximumRank
  omega

theorem logarithmic (d : ℕ) :
    Nat.clog 4 (d+1) ≤ d - maximumRank d ∧ d - maximumRank d ≤ Nat.clog 2 (d+1) := by
  rw [maximumRank, Nat.sub_sub_self (deficit_le d)]
  exact ⟨Nat.clog_le_of_le_pow (block_cap (deficit_spec d)),
    deficit_min (binary_block (Nat.le_pow_clog (by decide : 1 < 2) _))⟩


/-- Repeating one prime's finite block is enough for all sufficiently large
    dimensions. Different blocks need not use the same prime. -/
theorem block_product (h : Block b r) (k : ℕ) (hn : n ≤ b^k) : Block n (k*r) := by
  obtain ⟨p,hp,v,hv⟩ := h
  letI := Fact.mk hp
  have hc : Fintype.card (Fin n) ≤ Fintype.card (Fin k → Fin b) := by
    simpa [Fintype.card_fun] using hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let e : Fin k × Fin r ≃ Fin (k*r) := finProdFinEquiv
  let V : Fin n → Vec p (k*r) := fun i x ↦ v (f i (e.symm x).1) (e.symm x).2
  refine ⟨p,hp,V,?_⟩
  intro u hz i j
  apply f.injective
  funext l
  have hsum : ∑ s, v (f (u s) l) = 0 := by
    funext x
    have he := congrFun hz (e (l,x))
    simpa only [sum_apply,V,Equiv.symm_apply_apply,Pi.zero_apply] using he
  exact hv (fun s ↦ f (u s) l) hsum i j

theorem block_bound (h : Block b r) (hb : 1 < b) (d : ℕ) :
    deficit d ≤ Nat.clog b (d+1) * r :=
  deficit_min (block_product h _ (Nat.le_pow_clog hb _))

theorem deficit_of_small (h : 1 ≤ d) : 0 < deficit d := by
  have hle := block_cap (deficit_spec d)
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,pow_zero] at hle
  omega

assert_kernel_only ordinary_duality
assert_kernel_only binary_block
assert_kernel_only maximal
assert_kernel_only attains
assert_kernel_only logarithmic
assert_kernel_only block_product
assert_kernel_only block_bound

end EmptySimplex
