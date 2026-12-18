import TetraStereo.Combinatorics.ZakharovSixDescent
import TetraStereo.ZakharovLower
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Lemmas

/-!
# From simultaneous specialization to the intrinsic lattice maximum

This bridge uses the comparison, intrinsic configuration and L definitions of
the dimension-five proof. Repetitions enter the comparison with multiplicity.
-/

noncomputable section
namespace Zakharov.Six
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {P H : Type} {K : Type*} [Field K] [CharZero K]

def used (w : Comparison ι) := univ.image w.left

/-- The signed difference of the two barycentric representations, multiplied
by the length of the left list to clear its denominator. -/
def delta (w : Comparison ι) (i : ι) : ℚ :=
  (∑ k, if w.left k = i then (1 : ℚ) else 0) -
  w.len * ∑ k, if w.right k = i then (w.coeff k : ℚ) else 0

theorem delta_sum (w : Comparison ι) (r : ι → ℚ) :
    ∑ i, delta w i * r i = (∑ k, r (w.left k)) -
      w.len * ∑ k, (w.coeff k : ℚ) * r (w.right k) := by
  simp only [delta, sub_mul, mul_assoc, sum_sub_distrib, sum_mul, ← mul_sum]
  congr 1
  · rw [sum_comm]
    simp [ite_mul]
  · rw [sum_comm]
    simp [ite_mul]

theorem delta_base (w : Comparison ι) (X : ι → P → ℚ)
    (h : weight X (delta w) = 0) : OnBase X (used w) (delta w) := by
  refine ⟨?_, ?_, h⟩
  · intro i hi
    have hl (k) : w.left k ≠ i := fun hk => hi (mem_image.mpr ⟨k, mem_univ _, hk⟩)
    have hr (k) : w.right k ≠ i := by
      obtain ⟨l, he⟩ := w.support k
      exact he ▸ hl l
    simp [delta, hl, hr]
  · have hm : (∑ k, (w.coeff k : ℚ)) = 1 := by exact_mod_cast w.mass
    simpa [hm] using delta_sum w (fun _ => 1)

/-- An algebraic local test on every mixed comparison surviving the projection. -/
def Local (X : ι → P → ℚ) (Y : ι → H → K) : Prop :=
  ∀ w : Comparison ι, weight X (delta w) = 0 →
    Detects (OnBase X (used w)) Y (delta w)

/-- A support is active when some mixed comparison survives the base test. -/
def Active (X : ι → P → ℚ) (s : Finset ι) : Prop :=
  ∃ w : Comparison ι, used w = s ∧ weight X (delta w) = 0

/-- One projection of the coefficient field works on every mixed comparison
and fixes every rational height entry. -/
theorem descend [Fintype H] {X : ι → P → ℚ} {Y : ι → H → K}
    (adm : Local X Y) (h : ∀ s, Active X s → LastLine (OnBase X s) Y) :
    ∃ f : K →ₗ[ℚ] ℚ, (∀ q : ℚ, f (q : K) = q) ∧
      ∀ w : Comparison ι, weight X (delta w) = 0 → weight (project f Y) (delta w) ≠ 0 := by
  obtain ⟨f, hf, hg⟩ := simultaneous
    (fun s : {s // Active X s} => OnBase X s.val) Y (fun s => h s.val s.property)
  refine ⟨f, project_rat f hf, ?_⟩
  intro w hw
  exact hg ⟨used w, w, rfl, hw⟩ _ (delta_base w X hw) (adm w hw)

variable {n d : ℕ}

/-- Common denominator, as in the dimension-five FaceLattice.clear argument. -/
theorem clear (X : Fin n → Fin d → ℚ) :
    ∃ (D : ℚ) (A : Configuration (Fin n) d), 0 < D ∧ ∀ i j, (A i j : ℚ) = D * X i j := by
  let den (p : Fin n × Fin d) := (X p.1 p.2).den
  let D := ∏ p, den p
  have pos : 0 < D := prod_pos fun _ _ => Rat.den_pos _
  have dvd (i j) : (X i j).den ∣ D := dvd_prod_of_mem den (mem_univ (i,j))
  choose f hf using dvd
  refine ⟨D,fun i j => (X i j).num * (f i j : ℤ),by exact_mod_cast pos,fun i j => ?_⟩
  have hd : ((X i j).den : ℚ) ≠ 0 := by exact_mod_cast (X i j).den_ne_zero
  have he := (div_eq_iff hd).mp (X i j).num_div_den
  rw [Int.cast_mul,Int.cast_natCast,hf i j,Nat.cast_mul,he]
  ring

theorem intrinsic_bound (X : Fin n → Fin d → ℚ)
    (hh : ∀ w : Comparison (Fin n), weight X (delta w) ≠ 0) : n ≤ L d := by
  obtain ⟨D, A, pos, scale⟩ := clear X
  refine le_csSup (lBounded d) (show n ∈ lSizes d from ⟨A, ?_⟩)
  intro w hw
  apply hh w
  ext j
  have eq : ∑ i, (A (w.left i) j : ℚ) =
      (w.len : ℚ) * ∑ k, (w.coeff k : ℚ) * A (w.right k) j := by
    have he := hw j
    unfold Comparison.agrees at he
    exact_mod_cast he
  simp only [weight, smul_eq_mul, Pi.zero_apply]
  rw [delta_sum, sub_eq_zero]
  apply mul_left_cancel₀ pos.ne'
  rw [mul_sum, mul_left_comm D, mul_sum]
  simpa only [scale, mul_left_comm D] using eq

/-- The bound is stated for the same L as in the dimension-five proof.
No loss of labels, change of dimension or restriction on the number of
overlapping supports is involved. -/
theorem bound [Fintype H] {X : Fin n → P → ℚ} {Y : Fin n → H → K}
    (e : P ⊕ H ≃ Fin d)
    (adm : Local X Y) (h : ∀ s, Active X s → LastLine (OnBase X s) Y) :
    n ≤ L d := by
  obtain ⟨f, _, hf⟩ := descend adm h
  let Z (i : Fin n) (j : Fin d) := Sum.elim (X i) (project f Y i) (e.symm j)
  apply intrinsic_bound Z
  intro w hw
  apply hf w
  · ext j
    simpa [weight, Z] using congrFun hw (e (.inl j))
  · ext j
    simpa [weight, Z] using congrFun hw (e (.inr j))

end Zakharov.Six
