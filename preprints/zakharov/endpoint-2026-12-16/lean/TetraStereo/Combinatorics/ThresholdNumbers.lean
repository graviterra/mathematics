import TetraStereo.Combinatorics.MomentFive

/-!
# Numerical parameters of the dimension-five field transfer

The maximal-support lemma turns simultaneous positive and signed averages
into a unit configuration. The remaining results check numerical bounds.
The short-row construction is in ShortBuild. PivotHeight and RationalTransfer
handle the univariate inputs. Deriving those inputs from geometry remains open in Lean.
-/
namespace Zakharov.FiveThreshold

def radius (e : ℕ) : ℕ := 252 * (1+253*(252*e)^2)

def minor : ℕ → ℕ
  | 0 => 1
  | t+1 => (t+2) * minor t * radius (minor t)

theorem radius_five : radius (minor 4) < 2^2685 := by decide +kernel
theorem minor_seven : minor 6 < 2^12074 := by decide +kernel

theorem free_variables {s n : ℕ} (hs : s ≤ 5) (hn : n ≤ 126) :
    s * (n-s-1) ≤ 600 := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem variables_at_prime {s p : ℕ} (hs : s ≤ 5) (hp : p.Prime) :
    s * (weak p 5 - s - 1) ≤ 600 :=
  free_variables hs (MomentFive.weak_bound_five hp)

theorem variables_at_max {s : ℕ} (hs : s ≤ 5) :
    s * (L 5 - s - 1) ≤ 600 :=
  free_variables hs MomentFive.lattice_bound_five

theorem guard_size : 10 * Nat.choose 132 6 < 2^36 := by decide +kernel

theorem augmented : 5040 * radius (minor 4) < 2^2698 := by decide +kernel

theorem small_exponent : (36 * 16^600) * (2*600+10) < 2^2416 := by decide +kernel

/-- Keep the tower symbolic throughout. -/
theorem tower {a b c n : ℕ} (h : a * b * c < 2^n) :
    (2:ℕ)^(((2^a)^b)^c) < 2^(2^(2^n)) := by
  rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

theorem threshold_size :
    (2:ℕ)^(((2^36)^(16^600))^(2*600+10)) < 2^(2^(2^2416)) :=
  tower small_exponent


open EmptySimplex.Contraction EmptySimplexPacking

theorem count_moments {p n d : ℕ} (hp : p.Prime) {v : Fin n → Space p d}
    (hv : Hollow p v) : n ≤ (d+1+(d-1)-1).choose (d-1) + 1 := by
  letI := Fact.mk hp
  by_cases hn : n = 0
  · subst n; exact Nat.zero_le _
  have le := Fintype.card_le_of_injective _ (moment_injection hv ⟨0,by omega⟩)
  simp only [Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin,← pow_succ'] at le
  have l := (Nat.pow_le_pow_iff_right hp.one_lt).mp le
  unfold Tests at l
  rwa [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin] at l

theorem field_caps {p : ℕ} (hp : p.Prime) : weak p 3 ≤ 11 ∧ weak p 4 ≤ 36 := by
  obtain ⟨_,h3⟩ := weakAttained hp 3
  obtain ⟨_,h4⟩ := weakAttained hp 4
  exact ⟨count_moments hp h3,count_moments hp h4⟩

theorem lattice_caps : L 3 ≤ 11 ∧ L 4 ≤ 36 := by
  obtain ⟨M,hM⟩ := eventual_lower 3
  obtain ⟨N,hN⟩ := eventual_lower 4
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M N)
  exact ⟨(hM p (by omega) pr).trans (field_caps pr).1,
    (hN p (by omega) pr).trans (field_caps pr).2⟩

theorem reduced_coordinates {s : ℕ} (hs : s ≤ 5) :
    (s-3)*(126-s-1) ≤ 240 ∧ (s-2)*(72-s-1) ≤ 198 ∧
      (s-2)*(72-s-1)+36 ≤ 234 := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem first_radii : radius (minor 0) < 2^32 ∧ radius (minor 1) < 2^98 ∧
    radius (minor 2) < 2^297 := by decide +kernel

theorem reduced_guard : (10+32+98+297)*Nat.choose 132 6 < 2^42 := by decide +kernel

theorem reduced_threshold :
    (2:ℕ)^(((2^42)^(16^240))^(2*240+10)) < 2^(2^(2^975)) :=
  tower (by decide +kernel)


/-- Bit budget for the derivative elimination. The input budget is 42. -/
def bits : ℕ → ℕ
  | 0 => 42
  | j+1 => 2 * bits j + j + 35

theorem bits_eq (j : ℕ) : bits j + j + 36 = 78 * 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [bits, pow_succ]; omega

theorem bits_min (j : ℕ) : 42 ≤ bits j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [bits]; omega

/-- Charge for all determinant sizes and for the extra derivative. -/
theorem derivative_step (j : ℕ) :
    2^28 * bits j * (2^bits j)^2 ≤ (2:ℕ)^bits (j+1) := by
  have hb : bits j ≤ 2^(7+j) := by
    rw [pow_add]
    have h := bits_eq j
    omega
  calc
    _ ≤ 2^28 * 2^(7+j) * (2^bits j)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = (2:ℕ)^bits (j+1) := by
      rw [← pow_mul, ← pow_add, ← pow_add, bits]
      congr 1
      omega

theorem remaining_factor (m : ℕ) : 2*m+10 ≤ 10*2^m := by
  induction m with
  | zero => exact Nat.le_refl 10
  | succ m ih => rw [pow_succ]; omega

theorem stage_exponent {j m : ℕ} (h : j + m ≤ 240) :
    bits j * (2*m+10) < 2^250 := by
  have hj : bits j ≤ 78*2^j := by have := bits_eq j; omega
  calc
    _ ≤ (78*2^j)*(10*2^m) := Nat.mul_le_mul hj (remaining_factor m)
    _ = (78*10) * 2^(j+m) := by rw [pow_add]; ac_rfl
    _ ≤ (78*10) * 2^240 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) h)
    _ < 2^250 := by decide +kernel

theorem symbolic_cutoff {b k a : ℕ} (h : b*k < 2^a) :
    (2:ℕ)^((2^b)^k) < 2^(2^(2^a)) := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

theorem derivative_threshold {j m : ℕ} (h : j + m ≤ 240) :
    (2:ℕ)^((2^bits j)^(2*m+10)) < 2^(2^(2^250)) :=
  symbolic_cutoff (stage_exponent h)

assert_kernel_only bits_eq
assert_kernel_only bits_min
assert_kernel_only derivative_step
assert_kernel_only derivative_threshold
#print axioms Zakharov.FiveThreshold.derivative_threshold

assert_kernel_only field_caps
assert_kernel_only lattice_caps
assert_kernel_only reduced_coordinates
assert_kernel_only first_radii
assert_kernel_only reduced_guard
assert_kernel_only reduced_threshold
#print axioms Zakharov.FiveThreshold.reduced_threshold

assert_kernel_only radius_five
assert_kernel_only minor_seven
assert_kernel_only guard_size
assert_kernel_only variables_at_max
assert_kernel_only variables_at_prime
assert_kernel_only augmented
assert_kernel_only threshold_size
#print axioms Zakharov.FiveThreshold.threshold_size

/-! Maximal supports admitting a signed average give an intrinsic unit configuration.
    The positive lists have been repeated to a common length D. -/
namespace Supports
open Finset
variable {ι κ : Type} [Fintype ι] {d : ℕ}
abbrev Included (u v : ι → ℕ) := ∀ i, u i ≠ 0 → v i ≠ 0

def Fault (A : Configuration ι d) (u : ι → ℕ) : Prop :=
  ∃ z : ι → ℤ, (∀ i, z i ≠ 0 → u i ≠ 0) ∧ (∑ i, z i) = 1 ∧
    ∀ j, (∑ i, (u i : ℤ) * A i j) = (∑ i, (u i : ℤ)) * ∑ i, z i * A i j

theorem maximal_averages (A : Configuration ι d) (Y : Configuration κ d)
    (u : κ → ι → ℕ) (z : κ → ι → ℤ) (D : ℕ)
    (hmass : ∀ a, ∑ i, u a i = D)
    (havg : ∀ a j, (∑ i, (u a i : ℤ) * A i j) = (D : ℤ) * Y a j)
    (hsupp : ∀ a i, z a i ≠ 0 → u a i ≠ 0)
    (hsum : ∀ a, ∑ i, z a i = 1)
    (hsigned : ∀ a j, ∑ i, z a i * A i j = Y a j)
    (hmax : ∀ a v, Fault A v → Included (u a) v → Included v (u a))
    (hsep : ∀ a b, Included (u a) (u b) → a = b) :
    UnitConfig Y := by
  intro w hw
  let v (i : ι) := ∑ l, u (w.left l) i
  let Z (i : ι) := ∑ l, w.coeff l * z (w.right l) i
  have inc (l : Fin w.len) : Included (u (w.left l)) v := by
    intro i hi
    exact Nat.ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le
      (single_le_sum (f := fun l => u (w.left l) i) (fun _ _ => Nat.zero_le _) (mem_univ l)))
  have hz : Fault A v := by
    refine ⟨Z, ?_, ?_, ?_⟩
    · intro i hzi hvi
      apply hzi
      apply sum_eq_zero
      intro l _
      obtain ⟨k,hk⟩ := w.support l
      have e : z (w.right l) i = 0 := by
        by_contra h
        apply inc k i _ hvi
        rw [hk]
        exact hsupp _ _ h
      rw [e, mul_zero]
    · unfold Z
      rw [sum_comm]
      simp only [← mul_sum, hsum, mul_one, w.mass]
    · intro j
      have mass : (∑ i, (v i : ℤ)) = (w.len : ℤ) * (D : ℤ) := by
        rw [← Nat.cast_sum]
        unfold v
        rw [sum_comm]
        simp [hmass]
      have right : (∑ i, Z i * A i j) = ∑ l, w.coeff l * Y (w.right l) j := by
        unfold Z
        simp only [sum_mul, mul_assoc]
        rw [sum_comm]
        simp only [← mul_sum, hsigned]
      rw [mass, right, mul_comm (w.len : ℤ), mul_assoc, ← hw j]
      unfold v
      simp only [Nat.cast_sum, sum_mul]
      rw [sum_comm]
      simp only [havg, mul_sum]
  obtain ⟨a,b,ne⟩ := w.mixed
  exact ne (hsep _ _ (fun i hi => hmax _ _ hz (inc b) i (inc a i hi)))

assert_kernel_only maximal_averages
#print axioms Zakharov.FiveThreshold.Supports.maximal_averages
end Supports

theorem linear_budgets :
    3000 + 6*2685 + 13 < 20000 ∧
    630*(20000+17+10)+17+20000 < 2^24 ∧
    (105125+1)*2^14 < 2^31 ∧
    (105125+1)*2^24 + 21025*(16120+7) < 2^41 ∧
    1+36+36*11+36*11*4+36*11*4*2 < 21025 := by decide +kernel

theorem planar_caps : L 2 ≤ 4 ∧ L 1 ≤ 2 := by
  obtain ⟨M,hM⟩ := eventual_lower 2
  obtain ⟨N,hN⟩ := eventual_lower 1
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M N)
  obtain ⟨_,h₂⟩ := weakAttained pr 2
  obtain ⟨_,h₁⟩ := weakAttained pr 1
  exact ⟨(hM p (by omega) pr).trans (count_moments pr h₂),
    (hN p (by omega) pr).trans (count_moments pr h₁)⟩

theorem eight_stage {j m : ℕ} (h : j + m ≤ 8) :
    bits j < 2^15 ∧ 45 + bits j * (m+1) < 20000 := by
  have hj : j ≤ 8 := by omega
  have hb := bits_eq j
  have hm : m ≤ 8-j := by omega
  have hle : bits j * (m+1) ≤ bits j * (8-j+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hm)
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] at hb hle ⊢ <;>
    omega

set_option exponentiation.threshold 21000 in
theorem eight_cost {j m : ℕ} (h : j + m ≤ 8) :
    2^30 * bits j * (2^bits j)^(m+1) < (2:ℕ)^20000 := by
  obtain ⟨hb,he⟩ := eight_stage h
  calc
    _ ≤ 2^30 * 2^15 * (2^bits j)^(m+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb.le)
    _ = 2^(45 + bits j * (m+1)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) he

theorem eight_threshold {j m : ℕ} (h : j + m ≤ 8) :
    (2:ℕ)^(2^30 * bits j * (2^bits j)^(m+1)) < 2^(2^20000) :=
  Nat.pow_lt_pow_right (by decide) (eight_cost h)

assert_kernel_only planar_caps
assert_kernel_only linear_budgets
assert_kernel_only eight_threshold
#print axioms Zakharov.FiveThreshold.eight_threshold

theorem six_stage {j m : ℕ} (h : j + m ≤ 6) :
    45 + bits j * (m+1) < 5000 := by
  have hj : j ≤ 6 := by omega
  have hb := bits_eq j
  have hm : m ≤ 6-j := by omega
  have hle : bits j * (m+1) ≤ bits j * (6-j+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hm)
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] at hb hle ⊢ <;>
    omega

set_option exponentiation.threshold 5100 in
theorem six_threshold {j m : ℕ} (h : j + m ≤ 6) :
    (2:ℕ)^(2^30 * bits j * (2^bits j)^(m+1)) < 2^(2^5000) := by
  have hb := (eight_stage (j := j) (m := m) (by omega)).1
  apply Nat.pow_lt_pow_right (by decide)
  calc
    _ ≤ 2^30 * 2^15 * (2^bits j)^(m+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb.le)
    _ = 2^(45 + bits j * (m+1)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (six_stage h)

assert_kernel_only six_threshold
#print axioms Zakharov.FiveThreshold.six_threshold
end Zakharov.FiveThreshold
