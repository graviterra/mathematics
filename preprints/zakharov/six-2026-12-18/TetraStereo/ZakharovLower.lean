import TetraStereo.Combinatorics.EmptySimplexContraction
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Int.Interval

/-!
# The intrinsic configuration lower bound in every dimension

An integral configuration is tested by averaging a finite list and comparing
with a signed affine combination of labels in that list. Repetition of the
list entries represents positive rational barycentric weights. No ambient
saturation is imposed on the signed combination.
-/

namespace Zakharov
open Finset EmptySimplexPacking

variable {ι : Type} {d n p q m : ℕ}

abbrev Configuration (ι : Type) (d : ℕ) := ι → Fin d → ℤ

structure Comparison (ι : Type) where
  len : ℕ
  left : Fin len → ι
  mixed : ∃ i j, left i ≠ left j
  terms : Type
  [finite : Fintype terms]
  right : terms → ι
  support : ∀ j, ∃ i, left i = right j
  coeff : terms → ℤ
  mass : ∑ i, coeff i = 1

attribute [instance] Comparison.finite

def Comparison.agrees (w : Comparison ι) (row : ι → ℤ) : Prop :=
  ∑ i, row (w.left i) = (w.len : ℤ) * ∑ j, w.coeff j * row (w.right j)

def UnitConfig (A : Configuration ι d) : Prop :=
  ∀ w : Comparison ι, (∀ j, w.agrees (fun i => A i j)) → False

def reduce (p : ℕ) (A : Configuration ι d) (i : ι) : Fin d → ZMod p :=
  fun j => A i j

def lSizes (d : ℕ) : Set ℕ := {n | ∃ A : Configuration (Fin n) d, UnitConfig A}

def wSizes (p d : ℕ) : Set ℕ :=
  {n | ∃ X : Fin n → Fin d → ZMod p, Hollow p X}

noncomputable def L (d : ℕ) : ℕ := sSup (lSizes d)
noncomputable def weak (p d : ℕ) : ℕ := sSup (wSizes p d)

/-- Distinct failing primes cannot give the same support and average. -/
theorem different_records {A : Configuration ι d} (h : UnitConfig A)
    (hp : p.Prime) (hq : q.Prime)
    (f : Fin p → ι) (g : Fin q → ι) (mixed : ∃ i j, f i ≠ f j)
    (same : ∀ j, ∃ i, f i = g j) (y : Fin d → ℤ)
    (hf : ∀ j, ∑ i, A (f i) j = (p : ℤ) * y j)
    (hg : ∀ j, ∑ i, A (g i) j = (q : ℤ) * y j) : p = q := by
  by_contra ne
  have hb := Nat.gcd_eq_gcd_ab p q
  rw [((Nat.coprime_primes hp hq).mpr ne).gcd_eq_one, Nat.cast_one] at hb
  let w : Comparison ι := {
    len := p, left := f, mixed := mixed, terms := Fin p ⊕ Fin q
    right := Sum.elim f g
    support := by
      rintro (i|i)
      · exact ⟨i, rfl⟩
      · exact same i
    coeff := Sum.elim (fun _ => p.gcdA q) (fun _ => p.gcdB q)
    mass := by simpa [Fintype.sum_sum_type] using hb.symm }
  apply h w
  intro j
  simp only [Comparison.agrees, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.mul_sum, hf, hg]
  calc
    _ = (p : ℤ) * ((p * p.gcdA q + q * p.gcdB q) * y j) := by rw [← hb, one_mul]
    _ = _ := by ring

/-- The infinite pigeonhole principle in an unbounded-index formulation. -/
theorem recurring {κ : Type} [Fintype κ] {R : ℕ → κ → Prop}
    (h : ∀ M, ∃ p, M ≤ p ∧ ∃ x, R p x) :
    ∃ x, ∀ M, ∃ p, M ≤ p ∧ R p x := by
  by_contra hn
  push_neg at hn
  choose cut hcut using hn
  obtain ⟨p, hp, x, hx⟩ := h (∑ i, cut i)
  exact hcut x p ((Finset.single_le_sum (f := cut) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)).trans hp) hx

private def radius (A : Configuration (Fin n) d) : ℤ :=
  ∑ i, ∑ j, |A i j|

private abbrev Record (A : Configuration (Fin n) d) :=
  Finset (Fin n) × (Fin d → ↥(Finset.Icc (-radius A) (radius A)))

private def failure (A : Configuration (Fin n) d) (p : ℕ) (r : Record A) : Prop :=
  p.Prime ∧ ∃ f : Fin p → Fin n, (∃ i j, f i ≠ f j) ∧
    (Finset.univ.image f = r.1) ∧
    ∀ j, ∑ i, A (f i) j = (p : ℤ) * (r.2 j).val

private theorem make_record {A : Configuration (Fin n) d} (hp : p.Prime)
    (hn : ¬Hollow p (reduce p A)) : ∃ r, failure A p r := by
  unfold Hollow at hn
  push_neg at hn
  obtain ⟨f, hz, i, j, hij⟩ := hn
  have div (k : Fin d) : (p : ℤ) ∣ ∑ i, A (f i) k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sum]
    simpa only [Pi.zero_apply, Finset.sum_apply, reduce] using congrFun hz k
  choose y hy using div
  have bounded (k : Fin d) : y k ∈ Finset.Icc (-radius A) (radius A) := by
    have ha (i : Fin p) : |A (f i) k| ≤ radius A := by
      exact (Finset.single_le_sum (f := fun j => |A (f i) j|)
        (fun _ _ => abs_nonneg _) (mem_univ k)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ (f i)))
    have hb : |(p : ℤ) * y k| ≤ p * radius A := by
      rw [← hy]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : Fin p, radius A := Finset.sum_le_sum fun i _ => ha i
        _ = _ := by simp
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hb
    have pos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    exact Finset.mem_Icc.mpr (abs_le.mp (le_of_mul_le_mul_left hb pos))
  exact ⟨(Finset.univ.image f, fun k => ⟨y k, bounded k⟩),
    hp, f, ⟨i, j, hij⟩, rfl, hy⟩

theorem eventual_reduction {A : Configuration (Fin n) d} (h : UnitConfig A) :
    ∃ M, ∀ p ≥ M, p.Prime → Hollow p (reduce p A) := by
  by_contra hn
  push_neg at hn
  have hbad : ∀ M, ∃ p, M ≤ p ∧ ∃ r, failure A p r := by
    intro M
    obtain ⟨p, hp, hp', hfail⟩ := hn M
    exact ⟨p, hp, make_record hp' hfail⟩
  obtain ⟨r, hr⟩ := recurring hbad
  obtain ⟨p, _, hp, f, hmix, hfr, hf⟩ := hr 0
  obtain ⟨q, hqg, hq, g, _, hgr, hg⟩ := hr (p+1)
  have same (j : Fin q) : ∃ i, f i = g j := by
    have he : g j ∈ Finset.univ.image f := by
      rw [hfr, ← hgr]
      exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    exact ⟨i, hi⟩
  have eq := different_records h hp hq f g hmix same (fun j => (r.2 j).val) hf hg
  omega

theorem wBounded (hp : p.Prime) (d : ℕ) : BddAbove (wSizes p d) := by
  letI := Fact.mk hp
  use 4^d
  rintro n ⟨X, hX⟩
  simpa using EmptySimplex.Contraction.weak_bound hX

theorem lBounded (d : ℕ) : BddAbove (lSizes d) := by
  use 4^d
  rintro n ⟨A,hA⟩
  obtain ⟨M,hM⟩ := eventual_reduction hA
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
  letI := Fact.mk hp
  simpa using EmptySimplex.Contraction.weak_bound (hM p hpM hp)

theorem lAttained (d : ℕ) : L d ∈ lSizes d := by
  apply Nat.sSup_mem _ (lBounded d)
  refine ⟨0, fun i => Fin.elim0 i, ?_⟩
  intro w _
  obtain ⟨i, _, _⟩ := w.mixed
  exact Fin.elim0 (w.left i)

theorem weakAttained (hp : p.Prime) (d : ℕ) : weak p d ∈ wSizes p d := by
  apply Nat.sSup_mem _ (wBounded hp d)
  refine ⟨0, fun i => Fin.elim0 i, ?_⟩
  intro f
  exact Fin.elim0 (f ⟨0, hp.pos⟩)

theorem eventual_lower (d : ℕ) : ∃ M, ∀ p ≥ M, p.Prime → L d ≤ weak p d := by
  obtain ⟨A, hA⟩ := lAttained d
  obtain ⟨M,hM⟩ := eventual_reduction hA
  exact ⟨M, fun p hpM hp => le_csSup (wBounded hp d)
    (show L d ∈ wSizes p d from ⟨reduce p A, hM p hpM hp⟩)⟩

assert_kernel_only Zakharov.eventual_lower

end Zakharov
