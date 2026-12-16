import TetraStereo.Combinatorics.ShortChord
import TetraStereo.Combinatorics.PhaseSpan

/-!
# Explicit affine separating rows

For s labels, the peak uses 2s copies of its short factor. The ratio
against the constant contribution is then bounded by the s-th power
of (2s+1)(2/δ)^2/m. The four elementary factor estimates below follow
the local lemmas of PhasePeak. The expansion and the duality theorem
are reused directly.
-/

namespace Zakharov.Short
open Finset Phase PhaseLift EmptySimplexPacking
open scoped Classical

variable {ι : Type} [Fintype ι]

private theorem sum_unit {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ j : Fin m, z^j.val‖ ≤ (m:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]

private theorem sum_far {z : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hz : ‖z‖ = 1) (hz' : δ ≤ ‖z - 1‖) (m : ℕ) :
    ‖∑ j : Fin m, z^j.val‖ ≤ 2 / δ := by
  rw [le_div_iff₀ hd, Fin.sum_univ_eq_sum_range (fun j => z^j)]
  refine (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans ?_
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)

private theorem small_factor {δ : ℝ} (hd : 0 < δ) {x : ι → ℂ}
    (hx : ∀ i, ‖x i‖ = 1) {i : ι} (hi : δ ≤ ‖x i - 1‖) (m : ℕ) :
    ‖∏ i, ∑ j : Fin m, (x i)^j.val‖ * m ≤
      2 / δ * (m:ℝ)^Fintype.card ι := by
  classical
  let f := fun a : ι => ‖∑ j : Fin m, (x a)^j.val‖
  let S := (univ : Finset ι).erase i
  have hf : 0 ≤ ∏ a ∈ S, f a := prod_nonneg fun _ _ => norm_nonneg _
  have hs : ∏ a ∈ S, f a ≤ ∏ _a ∈ S, (m:ℝ) :=
    prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => sum_unit (hx a) m
  have hr : (m:ℝ)^Fintype.card ι = (∏ _a ∈ S, (m:ℝ)) * m := by
    rw [show (m:ℝ)^Fintype.card ι = ∏ _a : ι, (m:ℝ) by simp]
    exact (prod_erase_mul _ (fun _ => (m:ℝ)) (mem_univ i)).symm
  rw [norm_prod, hr, ← mul_assoc]
  change (∏ a, f a) * m ≤ _
  rw [← mul_prod_erase _ f (mem_univ i)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (sum_far hd (hx i) hi m) hs hf (by positivity)) (by positivity)

private theorem wide_factor {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ‖∏ i, ∑ j : Fin (k*m+1), ((x i)⁻¹)^j.val‖ ≤
      (((k:ℝ)+1)*m)^Fintype.card ι := by
  have h : ((k*m+1:ℕ):ℝ) ≤ ((k:ℝ)+1)*m := by
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add_right (by exact_mod_cast hm : (1:ℝ) ≤ m) _
  rw [norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (g := fun _ => ((k:ℝ)+1)*m) fun i _ => ?_) (by simp)
  exact (sum_unit (z := (x i)⁻¹) (by rw [norm_inv, hx, inv_one]) _).trans h

private theorem squeeze {s k : ℕ} (hs : 0 < s) (hk : k = 2*s)
    {m A B C : ℝ} (hm : 0 < m) (hC : 0 < C) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (size : C^2 * ((k:ℝ)+1) < m)
    (hu : A*m ≤ C*m^s) (hv : B ≤ (((k:ℝ)+1)*m)^s) :
    A^k * B < (m^s)^k := by
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hm.le k)
  calc
    A^k * B * m^k = (A*m)^k * B := by rw [mul_pow]; ring
    _ ≤ (C*m^s)^k * (((k:ℝ)+1)*m)^s :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hA hm.le) hu k) hv hB (by positivity)
    _ = (C^2 * ((k:ℝ)+1))^s * (m^s)^k * m^s := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul C, ← hk]; ring
    _ < m^s * (m^s)^k * m^s :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ size (by positivity) hs.ne') (by positivity)) (by positivity)
    _ = (m^s)^k * m^k := by rw [hk, pow_mul m]; ring

private theorem separate [Nonempty ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {δ : ℝ} (hd : 0 < δ) {m k : ℕ} (hk : k = 2*Fintype.card ι)
    (size : (2/δ)^2 * ((k:ℝ)+1) < m)
    {A : Type} [Fintype A] [AddGroup A] (χ : A → ι → ℂ)
    (ha : ∀ g t i, χ (g+t) i = χ g i * χ t i) (hx : ∀ g i, ‖χ g i‖ = 1)
    (far : ∀ g, ¬ ∀ i, ‖χ g i / z i - 1‖ < δ) :
    ∃ a b : ι → Fin (k*m+1), (∀ g, mode (χ g) (fun i => a i) (fun i => b i) = 1) ∧
      mode z (fun i => a i) (fun i => b i) ≠ 1 := by
  have hm : (0:ℝ) < m := lt_trans (by positivity) size
  have bound : ∀ x : ι → ℂ, (∀ i, ‖x i‖ = 1) →
      (∃ i, δ ≤ ‖x i - 1‖) → ‖peak m k x‖ < ((m:ℝ)^Fintype.card ι)^k := by
    rintro x unit ⟨i,hi⟩
    rw [peak, norm_mul, norm_pow]
    exact squeeze Fintype.card_pos hk hm (by positivity) (norm_nonneg _) (norm_nonneg _)
      size (small_factor hd unit hi m) (wide_factor unit (Nat.cast_pos.mp hm) k)

  by_contra! h
  have hh : Respects χ z (k*m) := by
    intro a b ua ub he
    exact h (fun i => ⟨a i,Nat.lt_succ_of_le (ua i)⟩)
      (fun i => ⟨b i,Nat.lt_succ_of_le (ub i)⟩) he
  let F (g : A) := peak m k (fun i => χ g i / z i)
  have small (g : A) : (F g).re < ((m:ℝ)^Fintype.card ι)^k := by
    apply lt_of_le_of_lt (Complex.re_le_norm _)
    apply bound
    · intro i
      rw [norm_div, hx, hz, div_one]
    · have t := far g
      push_neg at t
      exact t
  have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := A)) (fun g _ => small g)
  rw [← Complex.re_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  exact not_lt_of_ge (lower m k χ z ha
    (fun i => norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
    (fun g i => norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)) hh) hs

def box (n E : ℕ) : ℕ := (2*n) * (1 + (2*n+1)*(2*n*E)^2)

theorem box_mono {s n e E : ℕ} (hs : s ≤ n) (he : e ≤ E) :
    box s e ≤ box n E := by
  unfold box
  gcongr

theorem prime_row [Nontrivial ι] {p d n E : ℕ} [Fact p.Prime]
    {X : ι → Fin d → ZMod p} (hh : Hollow p X)
    (hn : Fintype.card ι ≤ n) (he : 0 < E) {θ : ι → ℝ}
    (pos : ∀ i, 1 ≤ (Fintype.card ι : ℝ) * E * θ i) (total : ∑ i, θ i = 1) :
    ∃ r : ι → ℤ, (∀ i, |r i| ≤ (box n E : ℤ)) ∧
      (∃ c : ZMod p, ∃ u : Fin d → ZMod p, ∀ i, (r i : ZMod p) = c + ∑ j, u j * X i j) ∧
      ¬ ∃ v : ℤ, ∑ i, θ i * (r i : ℝ) = (v : ℝ) := by
  let s := Fintype.card ι
  have hs : 0 < s := Fintype.card_pos
  let δ : ℝ := 1 / (s * (E:ℝ))
  let k := 2*s
  let m := 1 + (k+1)*(2*s*E)^2
  have hd : 0 < δ := by unfold δ; positivity
  have lo (i : ι) : δ ≤ θ i := by
    rw [show δ = 1 / (s * (E:ℝ)) from rfl, div_le_iff₀ (by positivity),mul_comm]
    exact pos i
  have size : (2/δ)^2 * ((k:ℝ)+1) < m := by
    simp only [δ,m,one_div,div_inv_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat]
    ring_nf
    linarith
  let z := fun i => Complex.exp (2 * Real.pi * Complex.I * (θ i : ℂ))
  have hz (i : ι) : ‖z i‖ = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ i)
    push_cast at h
    unfold z
    convert h using 3
    ring
  letI : Fintype (H X) := Fintype.ofFinite _
  obtain ⟨a,b,ann,non⟩ := separate z hz hd rfl size (phase X) (phase_add X)
    (phase_norm X) (excludes hd lo total hh)
  refine ⟨diff a b, ?_, (nullRow_iff_affine X _).mp ?_, ?_⟩
  · intro i
    have hb : 2 * Fintype.card ι * m ≤ box n E := box_mono hn le_rfl
    have ha := (a i).isLt
    have hc := (b i).isLt
    unfold diff
    rw [abs_le]
    constructor <;> omega
  · intro g
    apply (phase_relation X _ g).mp
    rw [← explicitMode (phase X g) (fun i => Complex.exp_ne_zero _)]
    exact ann g
  · rintro ⟨v,hv⟩
    rw [explicitMode _ (fun i => Complex.exp_ne_zero _)] at non
    apply non
    simp only [← Complex.exp_int_mul, ← Complex.exp_sum]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨v, ?_⟩
    have h : ∑ i, (θ i : ℂ) * (diff a b i : ℂ) = (v : ℂ) := by exact_mod_cast hv
    rw [← h, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    ring

assert_kernel_only prime_row
assert_kernel_only box_mono
end Zakharov.Short
