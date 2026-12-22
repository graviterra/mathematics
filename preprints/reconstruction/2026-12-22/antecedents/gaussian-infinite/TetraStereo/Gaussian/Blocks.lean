import TetraStereo.Gaussian.Readings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.GaloisField

/-! The fixed sequence of finite binary experiments in §5.2. All choices
of encodings and slopes are independent of the prefix length. -/
noncomputable section
namespace Gaussian.Blocks

/-- Zero-based observer and block indices. The first block has two observers. -/
def block (n : ℕ) := Nat.log 2 (n+2) - 1

theorem «prefix» {n N : ℕ} (h : n < N) : block n < block N + 1 :=
  Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.log_mono_right (Nat.add_le_add_right h.le 2)) 1)

theorem log_bound (N : ℕ) :
    (block N : ℝ) + 1 ≤ 1 + Real.log ((N : ℝ) + 1) / Real.log 2 := by
  have h : N+2 ≤ 2^(Nat.log 2 (N+1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+1)
  have hu := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide : 1 < 2)] at hu
  have hb : block N ≤ Nat.log 2 (N+1) := by unfold block; omega
  rw [add_comm (block N : ℝ)]
  refine add_le_add le_rfl ((Nat.cast_le.mpr hb).trans ?_)
  simpa [Real.logb] using Real.natLog_le_logb (N+1) 2

abbrev Word (k : ℕ) := Fin (2^(k+1))

/-- Indexing the outcomes by k+1 binary digits. -/
def bits (k : ℕ) : (Fin (k+1) → Fin 2) ≃ Word k := finFunctionFinEquiv

/-- Choose one common encoding for both inputs and all outputs of this block. -/
def encode (k : ℕ) : Word k ≃ GaloisField 2 (k+1) := by
  letI := Fintype.ofFinite (GaloisField 2 (k+1))
  exact (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (k+1) (Nat.succ_ne_zero k)])).symm

/-- Transport a field reading back to the alphabet of words. -/
def readAt (k : ℕ) (i : Word k) (z : Word k × Word k) : Word k :=
  (encode k).symm (Readings.reading (some (encode k i)) (encode k z.1, encode k z.2))

/-- Every ordered pair of distinct slopes permutes all input word pairs. -/
theorem pairAt {k : ℕ} {i j : Word k} (h : i ≠ j) :
    Function.Bijective (fun z => (readAt k i z, readAt k j z)) := by
  let e := Equiv.prodCongr (encode k) (encode k)
  let t := Readings.relabel (some (encode k i)) (some (encode k j))
    (fun he => h ((encode k).injective (Option.some.inj he)))
  exact ((e.trans t).trans e.symm).bijective

/-- Each reading can also be completed by its second input word. -/
theorem singleAt {k : ℕ} (i : Word k) :
    Function.Bijective (fun z => (readAt k i z, z.2)) := by
  let e := Equiv.prodCongr (encode k) (encode k)
  let t := Readings.relabel (some (encode k i)) none (by simp)
  have ht : Function.Bijective (fun z => (readAt k i z, (encode k).symm (encode k z.2))) :=
    ((e.trans t).trans e.symm).bijective
  simpa only [Equiv.symm_apply_apply] using ht

theorem bounds {k n : ℕ} (hn : block n = k) :
    2^(k+1) ≤ n+2 ∧ n+2 < 2^(k+1) * 2 := by
  have hl : 1 ≤ Nat.log 2 (n+2) := by
    simpa using Nat.log_mono_right (b := 2) (show 2 ≤ n+2 by omega)
  have hk : k+1 = Nat.log 2 (n+2) := by unfold block at hn; omega
  rw [hk, ← pow_succ]
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩

/-- Within block k, number its observers from 0 to 2^(k+1)−1.
The value outside the block is immaterial. -/
def offset (k n : ℕ) : Word k :=
  if h : block n = k then
    ⟨n+2 - 2^(k+1), by have hu := (bounds h).2; omega⟩
  else 0

theorem distinct {k n m : ℕ} (hn : block n = k) (hm : block m = k) (hne : n ≠ m) :
    offset k n ≠ offset k m := by
  have h₁ := (bounds hn).1
  have h₂ := (bounds hm).1
  intro he
  have hv := congrArg Fin.val he
  simp only [offset, dif_pos hn, dif_pos hm] at hv
  omega

/-- The fixed enumeration exhausts each field's slopes exactly once. -/
theorem full (k : ℕ) (i : Word k) : ∃! n, block n = k ∧ offset k n = i := by
  let n := 2^(k+1) + i.val - 2
  have htwo : 2 ≤ 2^(k+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
  have hi : i.val < 2^(k+1) := i.isLt
  have hn : n+2 = 2^(k+1) + i.val := by unfold n; omega
  have hb : block n = k := by
    have he : Nat.log 2 (n+2) = k+1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    simp [block, he]
  have ho : offset k n = i := by
    apply Fin.ext
    simp only [offset, dif_pos hb]
    omega
  refine ⟨n, ⟨hb, ho⟩, ?_⟩
  rintro m ⟨hm, he⟩
  exact by_contra fun h => distinct hm hb h (he.trans ho.symm)

def report (k n : ℕ) := readAt k (offset k n)

theorem single (k n : ℕ) :
    Function.Bijective (fun z => (report k n z, z.2)) :=
  singleAt (offset k n)

theorem pair {k n m : ℕ} (hn : block n = k) (hm : block m = k) (hne : n ≠ m) :
    Function.Bijective (fun z => (report k n z, report k m z)) :=
  pairAt (distinct hn hm hne)

#print axioms «prefix»
#print axioms log_bound
#print axioms bits
#print axioms full
#print axioms pairAt
#print axioms single
#print axioms pair

end Gaussian.Blocks
