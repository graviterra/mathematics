import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.Combinatorics.EmptySimplexGeometry
import TetraStereo.Combinatorics.EmptySimplexArcRoots

/-!
# Arbitrary-rank constructions in the homogeneous simplex model

Take a projective evaluation arc with opposite pairs. In odd length, add the
two highest coefficient functionals and the negative of their sum. The root
bound with double vanishing at infinity saves one projective position.
-/

namespace EmptySimplexArc

open Finset EmptySimplex

variable {p a b h n : ℕ}

/-- Opposite pairs from the projective evaluations. -/
noncomputable def paired (p h b : ℕ) :
    (Fin (h+1) → ZMod p) →+ (Fin ((b+1)+(b+1)) → ZMod p) where
  toFun z := Fin.append (arc b z) (-(arc b z))
  map_zero' := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, arc_zero, neg_zero]
  map_add' z w := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.neg_apply, arc_add, neg_add]

/-- The extra three entries detect the next coefficient when the leading one vanishes. -/
def extra (z : Fin (h+1) → ZMod p) : Fin 3 → ZMod p :=
  ![z (Fin.last h), second z, -(z (Fin.last h) + second z)]

private theorem extra_zero : extra (0 : Fin (h+1) → ZMod p) = 0 := by
  funext i
  fin_cases i <;> simp [extra, second]

private theorem extra_add (z w : Fin (h+1) → ZMod p) :
    extra (z+w) = extra z + extra w := by
  funext i
  fin_cases i <;> simp [extra, second]
  abel

noncomputable def augmented (p h b : ℕ) :
    (Fin (h+1) → ZMod p) →+ (Fin (((b+1)+(b+1))+3) → ZMod p) where
  toFun z := Fin.append (paired p h b z) (extra z)
  map_zero' := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;> simp [extra_zero]
  map_add' z w := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;> simp [extra_add]

theorem paired_degree (z : Fin (h+1) → ZMod p) :
    ∑ i, paired p h b z i = 0 := by
  rw [Fin.sum_univ_add]
  change (∑ i : Fin (b+1), Fin.append (arc b z) (-arc b z) (Fin.castAdd (b+1) i)) +
     (∑ i : Fin (b+1), Fin.append (arc b z) (-arc b z) (Fin.natAdd (b+1) i)) = 0
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, sum_neg_distrib, add_neg_cancel]

theorem extra_degree (z : Fin (h+1) → ZMod p) : ∑ i, extra z i = 0 := by
  rw [Fin.sum_univ_three]
  simp [extra]
  abel

theorem augmented_degree (z : Fin (h+1) → ZMod p) :
    ∑ i, augmented p h b z i = 0 := by
  change (∑ i, Fin.append (paired p h b z) (extra z) i) = 0
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, paired_degree, extra_degree, add_zero]

variable [Fact p.Prime]

/-- One active pair contributes exactly p, and a missing pair contributes zero. -/
theorem paired_identity (z : Fin (h+1) → ZMod p) :
    (∑ i, (paired p h b z i).val) +
      (∑ i, if arc b z i = 0 then 1 else 0 : ℕ) * p = (b+1)*p := by
  change (∑ i, (Fin.append (arc b z) (-arc b z) i).val) + _ = _
  rw [Fin.sum_univ_add, sum_mul]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply]
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _i : Fin (b+1), p := by
      apply sum_congr rfl
      intro i _
      rw [ZMod.neg_val]
      by_cases h0 : arc b z i = 0
      · simp [h0]
      · simp [h0, Nat.add_sub_of_le (arc b z i).val_lt.le]
    _ = _ := by simp

theorem extra_height {z : Fin (h+1) → ZMod p}
    (hx : ¬(z (Fin.last h) = 0 ∧ second z = 0)) :
    p ≤ ∑ i, (extra z i).val := by
  apply Nat.le_of_dvd _ (height_integral (extra_degree z))
  rw [Fin.sum_univ_three]
  simp [extra, ZMod.val_pos]
  by_cases hz : z (Fin.last h) = 0
  · exact Or.inl (Or.inr (fun hs => hx ⟨hz,hs⟩))
  · exact Or.inl (Or.inl hz)

theorem paired_high (hb : b ≤ p) (ha : a+h ≤ b+1)
    {z : Fin (h+1) → ZMod p} (hz : z ≠ 0) :
    a*p ≤ ∑ i, (paired p h b z i).val := by
  have roots := arc_missing hb hz
  have balance := paired_identity (b := b) z
  have le : a + (∑ i, if arc b z i = 0 then 1 else 0 : ℕ) ≤ b+1 := by omega
  have scale := Nat.mul_le_mul_right p le
  rw [Nat.add_mul] at scale
  omega

theorem augmented_high (hb : b ≤ p) (ha : a+h ≤ b+2)
    {z : Fin (h+1) → ZMod p} (hz : z ≠ 0) :
    a*p ≤ ∑ i, (augmented p h b z i).val := by
  change a*p ≤ ∑ i, (Fin.append (paired p h b z) (extra z) i).val
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have roots := arc_missing hb hz
  have balance := paired_identity (b := b) z
  by_cases h0 : z (Fin.last h) = 0 ∧ second z = 0
  · rw [if_pos h0] at roots
    have le : a + (∑ i, if arc b z i = 0 then 1 else 0 : ℕ) ≤ b+1 := by omega
    have scale := Nat.mul_le_mul_right p le
    rw [Nat.add_mul] at scale
    omega
  · have le : a + (∑ i, if arc b z i = 0 then 1 else 0 : ℕ) ≤ (b+1)+1 := by omega
    have scale := Nat.mul_le_mul_right p le
    rw [Nat.add_mul, Nat.succ_mul] at scale
    have := extra_height h0
    omega

/-- A free elementary quotient with exactly r independent coordinates. -/
def Realized (p n a r : ℕ) : Prop :=
  ∃ S : Simplex n, Clear S a ∧ S.D = p ∧ Nat.card ↥S.H = p^r ∧
    ∃ f : (Fin r → ZMod p) →+ (Fin n → ZMod S.D),
      Function.Injective f ∧ S.H = f.range ∧ ∀ z, f z ∈ S.H

private theorem realize {r : ℕ} (ha : 0 < a)
    (f : (Fin r → ZMod p) →+ (Fin n → ZMod p))
    (tot : ∀ z, ∑ i, f z i = 0)
    (high : ∀ z, z ≠ 0 → a*p ≤ ∑ i, (f z i).val) :
    Realized p n a r := by
  let S : Simplex n :=
    { D := p
      pos := NeZero.pos p
      H := f.range
      degree := by
        intro c hc
        obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp hc
        exact tot z }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra hn
    have hh := high z hn
    rw [hz] at hh
    have h0 : a*p ≤ 0 := by simpa using hh
    exact (Nat.not_le_of_lt (Nat.mul_pos ha (NeZero.pos p))) h0
  refine ⟨S, (clear_iff S a).mpr ?_, rfl, ?_, f, inj, rfl, fun z => ⟨z,rfl⟩⟩
  · intro c hc hn
    obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ f.range from hc)
    exact high z (fun he => hn (he ▸ map_zero f))
  · let g : (Fin r → ZMod p) → ↥S.H := fun z => ⟨f z, ⟨z,rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · exact fun _ _ he => inj (congrArg Subtype.val he)
      · rintro ⟨c,hc⟩
        obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ f.range from hc)
        exact ⟨z,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem even (ha : 2 ≤ a) (_hh : 1 ≤ h) (hp : a+h ≤ p+1) :
    Realized p (2*(a+h)) a (h+1) := by
  let b := a+h-1
  have hb : b ≤ p := by omega
  rw [show 2*(a+h) = (b+1)+(b+1) by omega]
  exact realize (by omega) (paired p h b) paired_degree (fun _ hz => paired_high hb (by omega) hz)

theorem odd (ha : 2 ≤ a) (_hh : 1 ≤ h) (hp : a+h ≤ p+2) :
    Realized p (2*(a+h)+1) a (h+1) := by
  let b := a+h-2
  have hb : b ≤ p := by omega
  rw [show 2*(a+h)+1 = ((b+1)+(b+1))+3 by omega]
  exact realize (by omega) (augmented p h b) augmented_degree
    (fun _ hz => augmented_high hb (by omega) hz)

assert_kernel_only paired_degree
assert_kernel_only augmented_degree
assert_kernel_only paired_identity
assert_kernel_only extra_height
assert_kernel_only paired_high
assert_kernel_only augmented_high
assert_kernel_only even
assert_kernel_only odd

end EmptySimplexArc
