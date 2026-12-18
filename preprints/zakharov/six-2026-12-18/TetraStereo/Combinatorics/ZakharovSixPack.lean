import TetraStereo.Combinatorics.ZakharovSixReverse

/-!
# Consequences for arbitrary replacements

The limit field is fixed. Both the base and the heights can change.
Even an array with no prescribed relationship to the original prime
configurations satisfies the dimension bounds in every stable dimension.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K] {n h k d : ℕ}

def pack (x : Fin h → ℚ) (y : Fin k → K) : Fin (h+k) → K :=
  Fin.append (fun i => (x i : K)) y

theorem extend_test (a : (Fin h → ℚ) →ₗ[ℚ] K) (g : Module.Dual K (Fin k → K)) :
    ∃ f : Module.Dual K (Fin (h+k) → K), ∀ x y, f (pack x y) = a x + g y := by
  let b : Module.Dual K (Fin (h+k) → K) :=
    { toFun := fun z => ∑ i : Fin h, a (Pi.single i 1) * z (Fin.castAdd k i)
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  let c : (Fin (h+k) → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun z i => z (Fin.natAdd h i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨b + g.comp c, fun x y => ?_⟩
  have he : c (pack x y) = y := by ext i; simp [pack, c]
  rw [LinearMap.add_apply, LinearMap.comp_apply, he]
  congr 1
  have hx := congrArg a (pi_eq_sum_univ' x)
  simpa only [pack, b, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, map_sum,
    map_smul, Rat.smul_def, mul_comm] using hx.symm

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin k → K}

theorem Admissible.packed (adm : Admissible X Y) :
    Plain (fun i => pack (X i) (Y i)) := by
  intro w
  obtain ⟨r, c, a, g, hr, hn⟩ := adm w
  obtain ⟨f, hf⟩ := extend_test a g
  exact ⟨r, c, 0, f, fun i hi => by rw [hr i hi, hf, LinearMap.zero_apply, add_zero, add_assoc], hn⟩

namespace PrimeModel
variable (M : PrimeModel K)
include M

theorem bound_admissible (st : Stable (h+k)) (adm : Admissible X Y) :
    n ≤ L (h+k) :=
  M.bound_plain st adm.packed

theorem unsplit_plain {Z : Fin n → Fin (d+1) → K}
    (st : Stable d) (hn : L (d+1) < n) (ha : Plain Z)
    (f : Module.Dual K (Fin (d+1) → K)) (v w : K)
    (hb : ∀ i, f (Z i) = v ∨ f (Z i) = w) : f = 0 := by
  by_contra hf
  exact hn.not_ge ((M.binary_bound st ha f hf v w hb).trans (dimension_step d))

/-- Two levels are impossible even after changing the entire array. -/
theorem unsplit (st : Stable d) (hn : L (d+1) < n) (hd : h+k = d+1)
    (adm : Admissible X Y) : Unsplit X Y := by
  intro a g v w hb
  obtain ⟨f, hf⟩ := extend_test a g
  have hz : f = 0 := by
    have he : ∀ (Z : Fin n → Fin (h+k) → K), Plain Z →
        ∀ (l : Module.Dual K (Fin (h+k) → K)),
          (∀ i, l (Z i) = v ∨ l (Z i) = w) → l = 0 := by
      rw [hd]
      exact fun _ ha l => M.unsplit_plain st hn ha l v w
    exact he _ adm.packed f (fun i => by rw [hf]; exact hb i)
  constructor
  · apply LinearMap.ext
    intro x
    simpa only [hz, LinearMap.zero_apply, map_zero, add_zero] using (hf x 0).symm
  · apply LinearMap.ext
    intro y
    simpa only [hz, LinearMap.zero_apply, map_zero, zero_add] using (hf 0 y).symm

end PrimeModel

end Zakharov.Six
