import TetraStereo.Combinatorics.ZakharovSixDirections

/-!
# Eventual separation with a different integral array on each support

This is the support-dependent version of the finite-record argument in
`ZakharovLower`. The record includes the exact positive support. Repeating
a record at two distinct primes therefore produces a comparison on which
the same integral array is used in both sums.
-/

namespace Zakharov.Six
open Finset

variable {n d p q : ℕ} (A : Finset (Fin n) → Configuration (Fin n) d)

/-- Each fixed integer row has uniformly bounded integral means. -/
private theorem bounded_mean (B : Configuration (Fin n) d)
    (hp : p.Prime) (f : Fin p → Fin n) (k : Fin d) (y : ℤ)
    (hy : ∑ i, B (f i) k = (p : ℤ) * y) :
    |y| ≤ ∑ i, |B i k| := by
  have ht : |(p : ℤ) * y| ≤ p * ∑ i, |B i k| := by
    rw [← hy]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin p, ∑ i, |B i k| := sum_le_sum fun i _ =>
        single_le_sum (f := fun j => |B j k|) (fun _ _ => abs_nonneg _) (mem_univ (f i))
      _ = _ := by simp
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at ht
  exact le_of_mul_le_mul_left ht (by exact_mod_cast hp.pos)

/-- For a fixed support, Bézout's identity converts a repeated integral
mean into a signed representation of total mass one. -/
private theorem repeat_record
    (sep : ∀ w : Comparison (Fin n), ¬ ∀ k, w.agrees (fun i => A (used w) i k))
    (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (s : Finset (Fin n)) (f : Fin p → Fin n) (g : Fin q → Fin n)
    (mixed : ∃ i j, f i ≠ f j) (hs : univ.image f = s) (hs' : univ.image g = s)
    (y : Fin d → ℤ)
    (hf : ∀ j, ∑ i, A s (f i) j = (p : ℤ) * y j)
    (hg : ∀ j, ∑ i, A s (g i) j = (q : ℤ) * y j) : False := by
  have hb := Nat.gcd_eq_gcd_ab p q
  rw [((Nat.coprime_primes hp hq).mpr lt.ne).gcd_eq_one, Nat.cast_one] at hb
  let w : Comparison (Fin n) := {
    len := p, left := f, mixed := mixed, terms := Fin p ⊕ Fin q
    right := Sum.elim f g
    support := by
      rintro (i|j)
      · exact ⟨i, rfl⟩
      · have he : g j ∈ univ.image f := by
          rw [hs, ← hs']
          exact mem_image_of_mem g (mem_univ _)
        obtain ⟨i, _, hi⟩ := mem_image.mp he
        exact ⟨i, hi⟩
    coeff := Sum.elim (fun _ => p.gcdA q) (fun _ => p.gcdB q)
    mass := by simpa [Fintype.sum_sum_type] using hb.symm }
  have hsupp : used w = s := by
    rw [← hs]
    ext i
    simp [used, w]
  apply sep w
  intro j
  rw [hsupp]
  simp only [Comparison.agrees, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.mul_sum, hf, hg]
  calc
    _ = (p : ℤ) * ((p * p.gcdA q + q * p.gcdB q) * y j) := by rw [← hb, one_mul]
    _ = _ := by ring

theorem records_bound
    (sep : ∀ w : Comparison (Fin n), ¬ ∀ k, w.agrees (fun i => A (used w) i k)) :
    ∃ M, ∀ p ≥ M, p.Prime → ∀ f : Fin p → Fin n,
      (∀ k, (p : ℤ) ∣ ∑ i, A (univ.image f) (f i) k) → ∀ i j, f i = f j := by
  by_contra hn
  push_neg at hn
  let Bad (p : ℕ) (s : Finset (Fin n)) : Prop :=
    p.Prime ∧ ∃ f : Fin p → Fin n, univ.image f = s ∧
      (∀ k, (p : ℤ) ∣ ∑ i, A s (f i) k) ∧ ∃ i j, f i ≠ f j
  have hbad : ∀ M, ∃ p, M ≤ p ∧ ∃ s, Bad p s := by
    intro M
    obtain ⟨p, hp, hprime, f, hf, i, j, hij⟩ := hn M
    exact ⟨p, hp, _, hprime, f, rfl, hf, i, j, hij⟩
  obtain ⟨s, hs⟩ := recurring hbad
  let R (k : Fin d) := ∑ i, |A s i k|
  let Means := ∀ k, ↥(Finset.Icc (-R k) (R k))
  let Fail (p : ℕ) (y : Means) : Prop :=
    p.Prime ∧ ∃ f : Fin p → Fin n, univ.image f = s ∧ (∃ i j, f i ≠ f j) ∧
      ∀ k, ∑ i, A s (f i) k = (p : ℤ) * (y k).val
  have hfail : ∀ M, ∃ p, M ≤ p ∧ ∃ y, Fail p y := by
    intro M
    obtain ⟨p, hp, hprime, f, supp, div, mix⟩ := hs M
    choose y hy using div
    have bound (k) : y k ∈ Finset.Icc (-R k) (R k) :=
      Finset.mem_Icc.mpr (abs_le.mp (bounded_mean (A s) hprime f k (y k) (hy k)))
    exact ⟨p, hp, fun k => ⟨y k, bound k⟩, hprime, f, supp, mix, hy⟩
  obtain ⟨y, hy⟩ := recurring hfail
  obtain ⟨p, _, hp, f, hf, mix, eq⟩ := hy 0
  obtain ⟨q, lt, hq, g, hg, _, eq'⟩ := hy (p+1)
  exact repeat_record A sep hp hq lt s f g mix hf hg (fun k => (y k).val) eq eq'

end Zakharov.Six

assert_kernel_only Zakharov.Six.records_bound
