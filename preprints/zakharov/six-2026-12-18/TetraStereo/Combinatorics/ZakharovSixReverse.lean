import TetraStereo.Combinatorics.ZakharovSixFailure
import TetraStereo.Combinatorics.ZakharovSixFiniteRows
import TetraStereo.Combinatorics.ZakharovSixRecords

/-!
# Specializing every admissible array in a prime limit field

The finite list of integral affine readings depends on the support.
A zero sum of length p gives integral averages for these readings.
The record bound is uniform, so we only take finite intersections.
-/

namespace Zakharov.Six
open Filter Finset EmptySimplexPacking

structure PrimeModel (K : Type) [Field K] where
  p : ℕ → ℕ
  prime : ∀ j, (p j).Prime
  grows : ∀ j, j ≤ p j
  u : Ultrafilter ℕ
  tends : (u : Filter ℕ) ≤ atTop
  φ : (∀ j, ZMod (p j)) →+* K
  onto : Function.Surjective φ
  vanishes : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0

variable {K : Type} [Field K] {n d : ℕ}

def Plain [CharZero K] (Y : Fin n → Fin d → K) : Prop :=
  Admissible (fun _ : Fin n => (0 : Fin 0 → ℚ)) Y

namespace PrimeModel
variable (M : PrimeModel K)

theorem lift_points (Y : Fin n → Fin d → K) :
    ∃ X : ∀ j, Fin n → Fin d → ZMod (M.p j),
      ∀ i k, M.φ (fun j => X j i k) = Y i k := by
  choose x hx using fun i k => M.onto (Y i k)
  exact ⟨fun j i k => x i k j, hx⟩

variable {X : ∀ j, Fin n → Fin d → ZMod (M.p j)}
  {Y : Fin n → Fin d → K}

theorem lift_integer
    (hx : ∀ i k, M.φ (fun j => X j i k) = Y i k)
    (s : Finset (Fin n)) (r : Fin n → ℤ)
    (c : K) (g : Module.Dual K (Fin d → K))
    (h : ∀ i ∈ s, (r i : K) = c + g (Y i)) :
    ∀ᶠ j in (M.u : Filter ℕ), ∃ (b : ZMod (M.p j)) (v : Fin d → ZMod (M.p j)),
      ∀ i ∈ s, (r i : ZMod (M.p j)) = b + ∑ k, v k * X j i k := by
  obtain ⟨C, hc⟩ := M.onto c
  choose V hv using fun k => M.onto (g (Pi.single k 1))
  let W (i : Fin n) : ∀ j, ZMod (M.p j) := C + ∑ k, V k * (fun j => X j i k)
  have ev : ∀ᶠ j in (M.u : Filter ℕ), ∀ i : s, (r i : ZMod (M.p j)) = W i j := by
    refine eventually_all.mpr fun i => ?_
    have he : M.φ ((r i : ∀ j, ZMod (M.p j)) - W i) = 0 := by
      simp only [W, map_sub, map_intCast, map_add, map_sum, map_mul, hx, hv, hc,
        sub_eq_zero, h i i.property]
      have hg := congrArg g (pi_eq_sum_univ' (Y i))
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, add_right_inj] using hg
    simpa only [Pi.sub_apply, Pi.intCast_apply, sub_eq_zero] using (M.vanishes _).mp he
  refine ev.mono fun j hj => ⟨C j, fun k => V k j, fun i hi => ?_⟩
  simpa only [W, Pi.add_apply, Finset.sum_apply, Pi.mul_apply] using hj ⟨i, hi⟩

private theorem divides {p : ℕ} {Z : Fin n → Fin d → ZMod p}
    (f : Fin p → Fin n) (hz : ∑ a, Z (f a) = 0)
    (r : Fin n → ℤ) (b : ZMod p) (v : Fin d → ZMod p)
    (hr : ∀ i ∈ univ.image f, (r i : ZMod p) = b + ∑ k, v k * Z i k) :
    (p : ℤ) ∣ ∑ a, r (f a) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sum]
  have he (a) := hr (f a) (mem_image_of_mem f (mem_univ a))
  simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, zero_add]
  rw [sum_comm]
  have he' (k) : ∑ a, Z (f a) k = 0 := by
    simpa only [sum_apply, Pi.zero_apply] using congrFun hz k
  simp only [← mul_sum, he', mul_zero, sum_const_zero]

variable [CharZero K]

/-- Every representative sequence of an admissible array is hollow
on a set in the presenting ultrafilter. -/
theorem reverse_transfer
    (hx : ∀ i k, M.φ (fun j => X j i k) = Y i k)
    (ha : Plain Y) : ∀ᶠ j in (M.u : Filter ℕ), Hollow (M.p j) (X j) := by
  obtain ⟨m, A, sep, rows⟩ := finite_rows ha
  obtain ⟨B, hB⟩ := records_bound A sep
  have ev : ∀ᶠ j in (M.u : Filter ℕ), ∀ s k,
      ∃ (b : ZMod (M.p j)) (v : Fin d → ZMod (M.p j)),
        ∀ i ∈ s, (A s i k : ZMod (M.p j)) = b + ∑ l, v l * X j i l := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun k => ?_
    obtain ⟨c, g, he⟩ := rows s k
    exact M.lift_integer hx s (fun i => A s i k) c g he
  refine (ev.and ((eventually_ge_atTop B).filter_mono M.tends)).mono fun j hj f hz => ?_
  apply hB _ (hj.2.trans (M.grows j)) (M.prime j) f
  intro k
  obtain ⟨b, v, hr⟩ := hj.1 (univ.image f) k
  exact divides f hz (fun i => A (univ.image f) i k) b v hr


include M in
theorem bound_plain (st : Stable d) (ha : Plain Y) : n ≤ L d := by
  obtain ⟨B, hB⟩ := st
  obtain ⟨Z, hz⟩ := M.lift_points Y
  obtain ⟨j, hj, hol⟩ := (((eventually_ge_atTop B).filter_mono M.tends).and
    (M.reverse_transfer hz ha)).exists
  rw [← hB _ (hj.trans (M.grows j)) (M.prime j)]
  exact le_csSup (wBounded (M.prime j) d) (show n ∈ wSizes (M.p j) d from ⟨Z j, hol⟩)

include M in
theorem binary_bound {Z : Fin n → Fin (d+1) → K}
    (st : Stable d) (ha : Plain Z)
    (g : Module.Dual K (Fin (d+1) → K)) (hg : g ≠ 0)
    (a b : K) (hb : ∀ i, g (Z i) = a ∨ g (Z i) = b) :
    n ≤ 2 * L d := by
  obtain ⟨B, hB⟩ := st
  obtain ⟨U, hu⟩ := M.lift_points Z
  have ev := lift_binary_pivot M.p M.u M.φ M.onto M.vanishes U g hg a b
    (fun i => by simpa only [hu] using hb i)
  obtain ⟨j, hj, hol, v, hv, s, t, ht⟩ := (((eventually_ge_atTop B).filter_mono M.tends).and
    ((M.reverse_transfer hu ha).and ev)).exists
  rw [← hB _ (hj.trans (M.grows j)) (M.prime j)]
  exact finite_binary_pivot (M.prime j) hol hv ht

end PrimeModel

/-- An exact criterion, in all dimensions. A putative exception may
be replaced by any admissible array over the same prime limit field. -/
theorem stable_iff_plain (d : ℕ) :
    Stable d ↔ ∀ (K : Type) [Field K] [CharZero K] (_ : PrimeModel K)
      (Y : Fin (L d + 1) → Fin d → K), ¬ Plain Y := by
  constructor
  · intro st K _ _ M Y ha
    exact Nat.not_succ_le_self _ (M.bound_plain st ha)
  intro h
  by_contra bad
  obtain ⟨p, X, hg, hp, hx⟩ := exceptional_family bad
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨K, _, _, φ, surj, hφ⟩ := limit_field_exact p hp hg u hu
  exact h K ⟨p, hp, hg, u, hu, φ, surj, hφ⟩ _ (transfer p hp X hx u φ (fun f => (hφ f).mpr))

end Zakharov.Six
