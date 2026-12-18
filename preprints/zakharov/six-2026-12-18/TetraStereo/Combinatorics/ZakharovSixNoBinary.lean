import TetraStereo.Combinatorics.ZakharovSixLiftRow
import TetraStereo.Combinatorics.ZakharovSixBinary
import TetraStereo.Combinatorics.ZakharovSixDouble
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# No binary projection of the limiting points

A nonzero functional may be constant on the points in the array. To
preserve its nonvanishing under partition transfer, first adjoin two
auxiliary vectors distinguished by the functional. Only the original
points enter the subsequent hollow-set count.
-/

namespace Zakharov.Six
open Filter EmptySimplexPacking Finset

variable {K : Type*} [Field K] {n d : ℕ}

/-- Transfer a binary partition with nonzero normal vector, even if
only one of the levels is occupied by the original labels. -/
theorem lift_binary_pivot (p : ℕ → ℕ) (u : Ultrafilter ℕ)
    (φ : (∀ j, ZMod (p j)) →+* K) (surj : Function.Surjective φ)
    (hφ : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0)
    (X : ∀ j, Fin n → Fin d → ZMod (p j))
    (g : Module.Dual K (Fin d → K)) (hg : g ≠ 0) (a b : K)
    (hb : ∀ i, g (fun k => φ (fun j => X j i k)) = a ∨
              g (fun k => φ (fun j => X j i k)) = b) :
    ∀ᶠ j in (u : Filter ℕ), ∃ v : Fin d → ZMod (p j), v ≠ 0 ∧
      ∃ s t : ZMod (p j), ∀ i, (∑ k, v k * X j i k) = s ∨ (∑ k, v k * X j i k) = t := by
  obtain ⟨b', hn, hl⟩ : ∃ b' : K, a ≠ b' ∧ (b = a ∨ b = b') := by
    by_cases he : b = a
    · exact ⟨a+1, by simp, Or.inl he⟩
    exact ⟨b, Ne.symm he, Or.inr rfl⟩
  have onto : Function.Surjective g := by
    obtain ⟨z, hz⟩ : ∃ z, g z ≠ 0 := by
      by_contra! he
      exact hg (LinearMap.ext he)
    exact fun t => ⟨(t / g z) • z, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]⟩
  obtain ⟨A, ha⟩ := onto a
  obtain ⟨B, hb'⟩ := onto b'
  choose x hx using fun k => surj (A k)
  choose y hy using fun k => surj (B k)
  let U (j : ℕ) : Fin (n+2) → Fin d → ZMod (p j) :=
    Fin.cons (fun k => x k j) (Fin.cons (fun k => y k j) (X j))
  let r (i : Fin (n+2)) := g (fun k => φ (fun j => U j i k))
  let l := Fin.succ (0 : Fin (n+1))
  have h₀ : r 0 = a := by simpa only [r, U, Fin.cons_zero, hx] using ha
  have h₁ : r l = b' := by simpa only [r, U, l, Fin.cons_succ, Fin.cons_zero, hy] using hb'
  have hor (i : Fin n) : r i.succ.succ = r 0 ∨ r i.succ.succ = r l := by
    rw [h₀, h₁]
    simp only [r, U, Fin.cons_succ]
    rcases hb i with h|h
    · exact .inl h
    rw [h]
    exact hl
  apply (lift_partition p u φ surj hφ U r g 0 (fun _ => (zero_add _).symm)).mono
  rintro j ⟨z, c, v, he, hz⟩
  refine ⟨v, ?_, z 0 - c, z l - c, fun i => ?_⟩
  · intro hv
    have h := (hz 0 l).mp (by simp [he, hv])
    exact hn (h₀.symm.trans (h.trans h₁))
  · have h : z i.succ.succ = z 0 ∨ z i.succ.succ = z l :=
      (hor i).imp (hz _ _).mpr (hz _ _).mpr
    have hh : z i.succ.succ - c = ∑ k, v k * X j i k := by
      simp only [he, U, Fin.cons_succ, add_sub_cancel_left]
    rw [← hh]
    exact h.imp (fun e => congrArg (· - c) e) (fun e => congrArg (· - c) e)

/-- A nonzero normal is enough for the two-level count. The two levels
can coincide and either of the filtered sets can be empty. -/
theorem finite_binary_pivot {p : ℕ} (hp : p.Prime) {X : Fin n → Fin (d+1) → ZMod p}
    (hX : Hollow p X) {v : Fin (d+1) → ZMod p} (hv : v ≠ 0)
    {s t : ZMod p} (hb : ∀ i, (∑ k, v k * X i k) = s ∨ (∑ k, v k * X i k) = t) :
    n ≤ 2 * weak p d := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  let R (i : Fin n) := (∑ l, v l * X i l) = s
  have ha := finite_level hp hX hk (univ.filter R) (b := s)
    (fun _ hi => (mem_filter.mp hi).2)
  have hz := finite_level hp hX hk (univ.filter fun i => ¬ R i) (b := t)
    (fun i hi => (hb i).resolve_left (mem_filter.mp hi).2)
  have h := Nat.add_le_add ha hz
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin, ← two_mul] at h
  exact h

/-- In every dimension, stability one dimension down excludes a
two-level functional on the limit of a family of counterexamples. -/
theorem unsplit_limit_step (p : ℕ → ℕ) (hp : ∀ j, (p j).Prime) (hg : ∀ j, j ≤ p j)
    (X : ∀ j, Fin (L (d+1) + 1) → Fin (d+1) → ZMod (p j))
    (hx : ∀ j, Hollow (p j) (X j)) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (φ : (∀ j, ZMod (p j)) →+* K) (surj : Function.Surjective φ)
    (hφ : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0)
    (lower : ∃ M, ∀ q ≥ M, q.Prime → weak q d = L d) :
    ∀ (g : Module.Dual K (Fin (d+1) → K)) (a b : K),
      (∀ i, g (fun k => φ (fun j => X j i k)) = a ∨
            g (fun k => φ (fun j => X j i k)) = b) → g = 0 := by
  intro g a b hb
  by_contra hn
  obtain ⟨M, hM⟩ := lower
  have ev := lift_binary_pivot p u φ surj hφ X g hn a b hb
  obtain ⟨j, hj, v, hv, s, t, h⟩ := (((eventually_ge_atTop M).filter_mono hu).and ev).exists
  have le := finite_binary_pivot (hp j) (hx j) hv h
  rw [hM _ (hj.trans (hg j)) (hp j)] at le
  exact Nat.not_succ_le_self _ (le.trans (dimension_step d))

/-- For a limiting dimension-six counterexample, the only linear
functional taking at most two values on the entire array is zero. -/
theorem unsplit_limit (p : ℕ → ℕ) (hp : ∀ j, (p j).Prime) (hg : ∀ j, j ≤ p j)
    (X : ∀ j, Fin (L 6 + 1) → Fin 6 → ZMod (p j))
    (hx : ∀ j, Hollow (p j) (X j)) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (φ : (∀ j, ZMod (p j)) →+* K) (surj : Function.Surjective φ)
    (hφ : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0)
    (five : ∃ M, ∀ q ≥ M, q.Prime → weak q 5 = L 5) :
    ∀ (g : Module.Dual K (Fin 6 → K)) (a b : K),
      (∀ i, g (fun k => φ (fun j => X j i k)) = a ∨
            g (fun k => φ (fun j => X j i k)) = b) → g = 0 :=
  unsplit_limit_step (d := 5) p hp hg X hx u hu φ surj hφ five

end Zakharov.Six
